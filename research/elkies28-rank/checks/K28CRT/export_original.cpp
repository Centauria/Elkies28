#define main k28_validated_original_main_unused
#include "ExactBlockedDet.cpp"
#undef main
#include <cstdint>
#include <fstream>
#include <iostream>
int main(int argc,char**argv)try{
 if(argc!=8){std::cerr<<"export_original MATRIX PRIME ROW_IDS OPS OUT_DIR SLAB_WIDTH PANEL (export, do NOT campaign det)\n";return 2;}
 int p=std::stoi(argv[2]),slab=std::stoi(argv[6]);
 Fp fp(p); if(!is_prime(p)||slab<1||slab>160)throw std::runtime_error("bad prime/slab");
 std::ifstream a(argv[1]);int m,n;if(!(a>>m>>n)||n<=0||m<n)throw std::runtime_error("bad A");
 auto r=literal_minor(a,m,n,argv[3],argv[4],fp,slab);
 std::string dir=argv[5];std::string name=dir+"/campaign-core-"+argv[2]+".bin";
 std::ofstream out(name,std::ios::binary);uint64_t magic=0x3154454f4352384bULL,prime=p,nOut=r.n;out.write((char*)&magic,8);out.write((char*)&prime,8);out.write((char*)&nOut,8);
 auto put=[&](double x){int v=fp.balance((int)fp.reduce(x));out.write((char*)&v,4);};
 for(double x:r.a)put(x);out.close();if(!out)throw std::runtime_error("core write");
 std::ofstream factor(name+".factor");int sign=r.sign<0?p-1:1;factor<<sign<<'\n';factor.close();if(!factor)throw std::runtime_error("factor write");
 std::cout<<"ORIGINAL_EXPORT p="<<p<<" raw_selected_dim="<<n<<" core_dim="<<r.n<<" factor="<<sign<<" output="<<name<<"\n";
 return 0;
}catch(const std::exception&e){std::cerr<<"EXPORT_ERROR "<<e.what()<<"\n";return 1;}
