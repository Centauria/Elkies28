#include <flint/nmod_mat.h>
#include <flint/flint.h>
// Independent exact determinant: FLINT integer field LUP + separately implemented
// permutation parity and modular diagonal product. No floating point or campaign LU.
#include <flint/flint.h>
#include <flint/nmod_mat.h>
#include <flint/longlong.h>
#include <flint/nmod.h>
#include <flint/ulong_extras.h>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using std::uint32_t; using std::uint64_t;
static void need(bool ok,const std::string&why){if(!ok)throw std::runtime_error(why);}
static bool prime(ulong p){if(p<3||p>1048576||p%2==0)return false;for(ulong q=3;q*q<=p;q+=2)if(p%q==0)return false;return true;}
// P is checked to be an actual permutation, then its cycle parity is computed.
static ulong parity(const std::vector<slong>&perm,ulong p){
    std::vector<bool>seen(perm.size());bool negative=false;
    for(size_t i=0;i<perm.size();++i)if(!seen[i]){
        seen[i]=true;
        for(slong j=perm[i];j!=static_cast<slong>(i);j=perm[j]){
            need(j>=0&&j<static_cast<slong>(perm.size())&&!seen[j],"nmod_mat_lu did not return permutation");
            seen[j]=true;negative=!negative;
        }
    }
    return negative?p-1:1;
}
int main(int argc,char**argv)try{
    need(argc>=5&&argc<=6,"usage: flint_lu --core FILE PRIME THREADS [default|classical|delayed|recursive] OR --text MATRIX PRIME THREADS [..]");
    const bool binary=std::string(argv[1])=="--core",text=std::string(argv[1])=="--text";
    need(binary||text,"must select --core or --text");
    const ulong p=std::stoul(argv[3]);const int threads=std::stoi(argv[4]);
    std::string algorithm=argc==6?argv[5]:"default";
    need(prime(p),"invalid prime");need(threads>=1&&threads<=16,"threads must be 1..16");
    need(algorithm=="default"||algorithm=="classical"||algorithm=="delayed"||algorithm=="recursive"||algorithm=="original","bad LU selection");
    flint_set_num_threads(threads);
    std::ifstream input(argv[2],std::ios::binary);need(bool(input),"cannot open matrix");
    ulong outer=1;slong n=0;
    const bool original = binary && algorithm=="original";
    if(algorithm=="original")algorithm="recursive";
    if(binary && !original){
        char magic[32]={};input.read(magic,32);need(input.good()&&!memcmp(magic,"K28_SECOND_RESIDUE_U_V1\n",24),"core header mismatch");
        uint32_t modulus;uint64_t dim;input.read(reinterpret_cast<char*>(&modulus),4);input.read(reinterpret_cast<char*>(&dim),8);
        need(input.good()&&modulus==p&&dim>0&&dim*dim<=120000000,"bad core header");n=static_cast<slong>(dim);
        std::string receipt=std::string(argv[2])+".factor";std::ifstream factor(receipt);
        std::string key;while(factor>>key){if(key=="OUTER_FACTOR"){need(bool(factor>>outer)&&outer<p,"bad outer factor");break;}std::string skip;std::getline(factor,skip);}
        need(outer<p && key=="OUTER_FACTOR","missing adjacent .factor receipt; projected U alone is not det B");
        while(factor>>key)if(key=="EXACT_LUP_VERIFIED"){int flag;factor>>flag;need(flag==1,"Schur verification failed");}
    }else if(original){
        const uint64_t MAGIC=0x3154454f4352384bULL;
        uint64_t magic,prime,dim;input.read(reinterpret_cast<char*>(&magic),8);input.read(reinterpret_cast<char*>(&prime),8);input.read(reinterpret_cast<char*>(&dim),8);
        need(input.good()&&magic==MAGIC&&prime==p&&dim>0&&dim*dim<=120000000,"original header mismatch");n=dim;
        std::string signPath(argv[2]);signPath+=".factor";std::ifstream sf(signPath);need(bool(sf>>outer)&&outer<p,"original adjacent .factor contains integer residue");
    }else{
        slong m;need(bool(input>>m>>n)&&m==n&&n>=0&&uint64_t(n)*n<=120000000,"text must start with square m n");
    }
    nmod_mat_t a;nmod_mat_init(a,n,n,p);
    const nmod_t modulus=nmod_mat_mod(a);
    for(slong i=0;i<n;++i){
        if(binary){
            std::vector<std::int32_t>row(static_cast<size_t>(n));input.read(reinterpret_cast<char*>(row.data()),n*4);need(bool(input),"truncated core row");
            for(slong j=0;j<n;++j){const auto x=row[j];need(x>=-static_cast<int>(p/2)&&x<=static_cast<int>(p/2),"core coefficient outside centered range");nmod_mat_entry(a,i,j)=nmod_set_ui(static_cast<ulong>(x<0 ? x+static_cast<int>(p) : x),modulus);}
        }else{
            slong width;need(bool(input>>width)&&width>=0&&width<=n,"bad row width");
            for(slong k=0,last=-1;k<width;++k){slong j;long long x;need(bool(input>>j>>x)&&j>last&&j<n,"bad input entry");last=j;ulong residue=static_cast<ulong>(x%static_cast<long long>(p));if(static_cast<long long>(residue)<0)residue+=p;nmod_mat_entry(a,i,j)=nmod_set_ui(residue,modulus);}
        }
    }
    char extra;need(!(input>>extra)&&input.eof(),"trailing matrix bytes");
    std::vector<slong>perm(n);const auto start=std::chrono::steady_clock::now();
    slong rank=algorithm=="classical"?nmod_mat_lu_classical(perm.data(),a,0):
               algorithm=="delayed"?nmod_mat_lu_classical_delayed(perm.data(),a,0):
               algorithm=="recursive"?nmod_mat_lu_recursive(perm.data(),a,0):nmod_mat_lu(perm.data(),a,0);
    need(rank==n,"matrix singular modulo p");
    ulong det=outer;
    for(slong i=0;i<n;++i){auto pivot=nmod_mat_entry(a,i,i);need(pivot!=0,"zero pivot");det=nmod_mul(det,pivot,modulus);if(det>=p)det-=p;}
    // FLINT's row-permutation vector maps each output row to the input row.
    // Both det(PA)=LU and det(P)*det(A)=det(U) must be read consistently.
    if(parity(perm,p)==p-1)det=nmod_neg(det,modulus);
    const double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout<<"SECOND_EXACT_FLINT_LU prime="<<p<<" n="<<n<<" det="<<det<<" rank="<<rank
             <<" outer_factor="<<outer<<" algorithm="<<algorithm<<" threads="<<threads<<" lu_seconds="<<seconds<<"\n";
    nmod_mat_clear(a);return 0;
}catch(const std::exception&e){std::cerr<<"FLINT_LU_ERROR: "<<e.what()<<"\n";return 1;}
