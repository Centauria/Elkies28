// Independently check a signed sparse literal minor determinant in F_p.
// Unlike ExactBlockedDet, uses nonnegative integer residues and only integer
// ops even on the fast path ( AVX512IFMA with an exact one-correction Barrett
// quotient). No BLAS, no floating point involved in any residue.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#if defined(__AVX512IFMA__) && !defined(K28_INT_SCALAR)
#include <immintrin.h>
#define IFMA 1
#endif

using W = std::uint64_t;
using E = std::pair<int, W>;
struct Op { int r, c; W f; bool pivot; };
using Clock = std::chrono::steady_clock;
static void need(bool x,const char* msg) { if (!x) throw std::runtime_error(msg); }
static bool prime(W p) {
    if (p < 3 || p >= (1<<20) || p % 2 == 0) return false;
    for (W j=3; j*j<=p; j+=2) if (p%j==0) return false;
    return true;
}
static int parse(const char* s) {
    std::size_t n;
    int a=std::stoi(s,&n);
    need(s[n]=='\0',"invalid decimal argument");
    return a;
}

struct Arithmetic {
    const W p, square;
#ifdef IFMA
    const __m512i zero, vp, mu, sq;
#endif
    explicit Arithmetic(W prime): p(prime),square(p*p)
#ifdef IFMA
        ,zero(_mm512_setzero_si512()),vp(_mm512_set1_epi64(p)),mu(_mm512_set1_epi64((((W(1)<<52)-1)/p)+1)),sq(_mm512_set1_epi64(square))
#endif
    {}
    W cast(long long x) const { const long long a=x%static_cast<long long>(p); return a<0 ? a+p : a; }
    W inverse(W x) const {
        need(x != 0,"zero inverse");
        W y=1;
        for (W j=p-2; j; j>>=1, x=x*x%p) if (j&1) y=y*x%p;
        return y;
    }
#ifdef IFMA
    __m512i reduce(__m512i x) const {
        // 0 <= x < 2^52, q=floor(x*ceil(2^52/p)/2^52) is exactly
        // floor(x/p) because the bias error is <1/p. The operands fit one IFMA digit.
        auto q=_mm512_madd52hi_epu64(zero,x,mu);
        const auto r=_mm512_sub_epi64(x,_mm512_madd52lo_epu64(zero,q,vp));
        return _mm512_mask_sub_epi64(r,_mm512_cmp_epu64_mask(r,vp,_MM_CMPINT_GE),r,vp);
    }
#endif
    [[clang::noinline]] void sub(W* to,const W* from,int len,W multiplier) const {
        int i=0;
#ifdef IFMA
        const auto v=_mm512_set1_epi64(multiplier);
        (void)v;
        for (; i+8<=len; i+=8) {
            const auto prod=_mm512_madd52lo_epu64(zero,v,_mm512_loadu_si512(from+i));
            const auto t=_mm512_sub_epi64(_mm512_add_epi64(sq,_mm512_loadu_si512(to+i)),prod);
            _mm512_storeu_si512(to+i,reduce(t));
        }
#endif
        const W f=multiplier;
        const auto modulus=this->p;
        for (; i<len; ++i) to[i]=(square+to[i]-f*from[i])%modulus;
    }
};

static int perm_sign(const std::vector<int>& perm) {
    std::vector<bool> seen(perm.size());
    int s=1;
    for (int i=0; i<int(perm.size()); ++i) if (!seen[i]) {
        seen[i]=true;
        for (int j=perm[i]; j!=i; j=perm[j]) {
            need(0<=j && j<int(perm.size()) && !seen[j],"bad row/column permutation");
            s=-s; seen[j]=true;
        }
    }
    return s;
}

static std::size_t size_for(int n) {
    need(n>=0 && W(n)*n<=110000000,"integer dense allocation cap");
    return std::size_t(n)*n;
}

struct Core { int n; W prefactor; std::vector<W> a; };
static Core project(std::ifstream& a,int m,int n,const Arithmetic& field,const char* row_ids,const char* ops_file,int slab) {
    std::ifstream ids(row_ids),ops(ops_file);
    std::string tag;
    int mm,nn,cnt;
    need(bool(ids>>tag>>mm>>nn>>cnt) && tag=="K28ROWS1" && mm==m && nn==n && cnt==n,"bad row IDs");
    std::vector<int> select(m,-1);
    for (int r=0,last=-1,i; r<n; ++r) {
        need(bool(ids>>i) && last<i && i<m,"bad selected row ID"); select[last=i]=r;
    }
    need(!(ids>>tag)&&ids.eof(),"trailing row IDs");
    need(bool(ops>>tag>>mm>>nn)&&tag=="K28INACTOPS1"&&mm==n&&nn==n,"bad reduced-tape shape");
    std::vector<Op> steps;
    std::vector<bool> seeded(n);
    std::vector<int> seed;
    while (ops>>tag) {
        int r,c;
        long long v;
        if (tag=="s") {
            need(bool(ops>>c)&&0<=c&&c<n&&!seeded[c],"invalid seed"); seeded[c]=true; seed.push_back(c);
        } else if (tag=="+") {
            need(bool(ops>>r>>c>>v)&&0<=r&&r<n&&0<=c&&c<n&&r!=c,"invalid addition"); steps.push_back({r,c,field.cast(v),false});
        } else if (tag=="p") {
            need(bool(ops>>r>>c)&&0<=r&&r<n&&0<=c&&c<n,"invalid elimination pivot"); steps.push_back({r,c,0,true});
        } else throw std::runtime_error("unknown operation");
    }
    need(ops.eof(),"bad reduction tape stream");
    std::sort(seed.begin(),seed.end());
    const int f=int(seed.size());
    const auto size=size_for(f);
    std::vector<int> seed_idx(n,-1),degree(n);
    for (int i=0;i<f;++i) seed_idx[seed[i]]=i;
    std::vector<std::vector<E>> ordinary(n), init_seed(f);
    for (int i=0,k;i<m;++i) {
        need(bool(a>>k)&&0<=k&&k<=n,"bad sparse input width");
        for (int t=0,c,last=-1;t<k;++t) {
            long long v;
            need(bool(a>>c>>v)&&last<c&&c<n&&v,"bad sparse input entry");last=c;
            const int r=select[i];
            if (r<0) continue;
            const W x=field.cast(v);
            if (!x) continue;
            if (seeded[c]) init_seed[seed_idx[c]].emplace_back(r,x);
            else { ordinary[r].emplace_back(c,x); ++degree[c]; }
        }
    }
    need(!(a>>tag)&&a.eof(),"trailing sparse input");
    W prefactor=1;
    std::vector<E> merge;
    std::vector<bool> dropped(n), removed_col(n);
    std::vector<int> rows,cols,live;
    std::vector<Op> adds;
    for (auto st:steps) {
        const auto [r,c,v,piv]=st;
        need(!dropped[r],"operation on removed row");
        auto& x=ordinary[r];
        if (piv) {
            need(!seeded[c]&&!removed_col[c]&&degree[c]==1,"pivot column not isolated");
            const auto i=std::lower_bound(x.begin(),x.end(),E{c,0});
            need(i!=x.end()&&i->first==c,"pivot value missing");
            prefactor=prefactor*i->second%field.p;
            for (auto [j,z]:x) --degree[j];
            std::vector<E>().swap(x);dropped[r]=removed_col[c]=true;
            rows.push_back(r);cols.push_back(c);
        } else {
            need(!dropped[c],"operation uses removed row");
            if (!v) continue;
            adds.push_back(st);
            merge.clear();
            const auto& y=ordinary[c];
            std::size_t i=0,j=0;
            while(i<x.size()&&j<y.size()) {
                if(x[i].first<y[j].first) merge.push_back(x[i++]);
                else if(y[j].first<x[i].first) {
                    merge.emplace_back(y[j].first,field.p-v*y[j].second%field.p);++degree[y[j++].first];
                } else {
                    const auto z=(field.square+x[i].second-v*y[j].second)%field.p;
                    if(z) merge.emplace_back(x[i].first,z); else --degree[x[i].first];
                    ++i;++j;
                }
            }
            while(i<x.size()) merge.push_back(x[i++]);
            while(j<y.size()) { merge.emplace_back(y[j].first,field.p-v*y[j].second%field.p);++degree[y[j++].first]; }
            x.swap(merge);
        }
    }
    need(int(rows.size())==n-f,"incomplete sparse elimination");
    for(int i=0;i<n;++i) if(!dropped[i]) live.push_back(i);
    rows.insert(rows.end(),live.begin(),live.end());cols.insert(cols.end(),seed.begin(),seed.end());
    if (perm_sign(rows)*perm_sign(cols)<0) prefactor=field.p-prefactor;
    std::vector<W> work(std::size_t(n)*std::min(slab,f)),out(size);
    for(int c=0;c<f;c+=slab) {
        const int len=std::min(slab,f-c);
        std::fill_n(work.data(),std::size_t(n)*len,W(0));
        for(int j=0;j<len;++j) for(auto [r,v]:init_seed[c+j]) work[std::size_t(r)*len+j]=v;
        for(auto [r,s,v,piv]:adds) field.sub(work.data()+std::size_t(r)*len,work.data()+std::size_t(s)*len,len,v);
        for(int r=0;r<f;++r) std::copy_n(work.data()+std::size_t(live[r])*len,len,out.data()+std::size_t(r)*f+c);
    }
    return {f,prefactor,std::move(out)};
}

static Core direct(std::ifstream& a,int n,const Arithmetic& field) {
    std::vector<W> block(size_for(n));
    for(int r=0,k;r<n;++r) {
        need(bool(a>>k)&&0<=k&&k<=n,"bad square width");
        for(int j=0,c,last=-1;j<k;++j) {
            long long v;
            need(bool(a>>c>>v)&&last<c&&c<n&&v,"bad square value");last=c;
            block[std::size_t(r)*n+c]=field.cast(v);
        }
    }
    std::string extra;
    need(!(a>>extra)&&a.eof(),"trailing square data");
    return {n,1,std::move(block)};
}

#ifdef IFMA
template<int nr,int nv>
static void update_tile(W* a,int n,int r,int c,int k,int e,const Arithmetic& f) {
    __m512i dot[nr][nv];
    for(int i=0;i<nr;++i) for(int j=0;j<nv;++j) dot[i][j]=f.zero;
    for(int h=k;h<e;++h) {
        __m512i u[nv];
        for(int j=0;j<nv;++j) u[j]=_mm512_loadu_si512(a+std::size_t(h)*n+c+8*j);
        for(int i=0;i<nr;++i) {
            const auto l=_mm512_set1_epi64(a[std::size_t(r+i)*n+h]);
            for(int j=0;j<nv;++j) dot[i][j]=_mm512_madd52lo_epu64(dot[i][j],l,u[j]);
        }
    }
    // Every input product is <p^2, K<=256. No 52-bit product or 64-bit
    // accumulator truncates. The subtraction fixed offset is 0 mod p.
    const auto bias=_mm512_set1_epi64(W(e-k)*f.square);
    for(int i=0;i<nr;++i) for(int j=0;j<nv;++j) {
        W* x=a+std::size_t(r+i)*n+c+8*j;
        const auto v=_mm512_sub_epi64(_mm512_add_epi64(_mm512_loadu_si512(x),bias),dot[i][j]);
        _mm512_storeu_si512(x,f.reduce(v));
    }
}
#endif

static void update(std::vector<W>& a,int n,int k,int e,const Arithmetic& f) {
    int r=e;
#ifdef IFMA
    // 6x32 register tiles. Operand ranges are fully nonnegative integers.
    for(;r+6<=n;r+=6) {
        int c=e;
        for(;c+32<=n;c+=32) update_tile<6,4>(a.data(),n,r,c,k,e,f);
        for(;c+8<=n;c+=8) update_tile<6,1>(a.data(),n,r,c,k,e,f);
        for(int i=r;i<r+6;++i) for(int j=c;j<n;++j) {
            W x=W(e-k)*f.square+a[std::size_t(i)*n+j];
            for(int h=k;h<e;++h) x-=a[std::size_t(i)*n+h]*a[std::size_t(h)*n+j];
            a[std::size_t(i)*n+j]=x%f.p;
        }
    }
#endif
    for(;r<n;++r) {
        int c=e;
#ifdef IFMA
        for(;c+32<=n;c+=32) update_tile<1,4>(a.data(),n,r,c,k,e,f);
        for(;c+8<=n;c+=8) update_tile<1,1>(a.data(),n,r,c,k,e,f);
#endif
        for(;c<n;++c) {
            W x=W(e-k)*f.square+a[std::size_t(r)*n+c];
            for(int h=k;h<e;++h) x-=a[std::size_t(r)*n+h]*a[std::size_t(h)*n+c];
            a[std::size_t(r)*n+c]=x%f.p;
        }
    }
}

static W mod_det(Core& core,const Arithmetic& f,int block) {
    const int n=core.n;
    auto& a=core.a;
    W d=core.prefactor;
    const auto row=[&](int r){return a.data()+std::size_t(r)*n;};
    for(int k=0;k<n;k+=n) {
        const int e=n; // Independent conservative base: full trailing rows.
        // `block` is a projection/build tuning input, not a mathematical
        // cut-off. I do not reuse a panel pivot row with pending multipliers.
        for(int c=k;c<n;++c) {
            int pr=c;
            for(;pr<n && row(pr)[c]==0;++pr) {}
            if(pr==n) return 0;
            // Pivot sign is explicit; no debug output on the receipt path.
            if(pr!=c) { std::swap_ranges(row(pr),row(pr)+n,row(c));d=f.p-d; }
            W* pivot_row=row(c);
            const W diagonal=pivot_row[c];
            const W inv=f.inverse(diagonal);
            d=d*diagonal%f.p;
            for(int r=c+1;r<n;++r) {
                W* target_row=row(r);
                target_row[c]=target_row[c]*inv%f.p;
                W normalized_multiplier=target_row[c];
                if(normalized_multiplier) f.sub(target_row+c+1,pivot_row+c+1,e-c-1,normalized_multiplier);
            }
        }
        need(e==n,"unexpected trailing panel in simple base");
    }
    return d;
}

int main(int argc,char** argv) try {
    need(argc==4||argc==7,"usage: integer-det MATRIX PRIME PANEL [ROW_IDS RESTRICTED_OPS SLAB_WIDTH]");
    const auto start=Clock::now();
    const int p=parse(argv[2]), block=parse(argv[3]);
    need(p>0 && prime(p) && 1<=block && block<=256,"bad prime or panel");
    const Arithmetic field(p);
    std::ifstream a(argv[1]);
    int m,n;
    need(bool(a>>m>>n)&&0<n&&n<=m&&m<=200000,"bad matrix shape");
    const int slab=argc==7?parse(argv[6]):1;
    need(1<=slab&&slab<=160,"bad slab width");
    need(argc!=4||m==n,"direct input must be square");
    auto c=argc==4?direct(a,n,field):project(a,m,n,field,argv[4],argv[5],slab);
    const auto start_lu=Clock::now();
    W det=mod_det(c,field,block);
    const std::chrono::duration<double> load=start_lu-start, lu=Clock::now()-start_lu;
    std::cout<<"EXACT_INTEGER_DET prime="<<p<<" n="<<n<<" residual_dim="<<c.n<<" det="<<det
             <<" load_seconds="<<load.count()<<" lu_seconds="<<lu.count()<<'\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr<<"error: "<<e.what()<<'\n';
    return 1;
}
