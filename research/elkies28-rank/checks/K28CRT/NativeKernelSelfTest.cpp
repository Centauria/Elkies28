// Primitive and fixed-panel unit tests for the modular determinant kernel.
// This program never reads campaign inputs or produces a receipt.
#define main K28_ENGINE_MAIN
#include "IndependentIntDet.cpp"
#undef main
#include <random>
int main() try {
    for (W p : {W(524287),W(1048573)}) {
        Arithmetic f(p);
        std::mt19937_64 gen(20261210);
        for (int i=0;i<10000;i++) {
            const W x=gen()%p, y=gen()%p, z=gen()%p;
            for (int len : {1,8,16}) {
                std::vector<W> a(len,x),b(len,y);
                f.sub(a.data(),b.data(),len,z);
                for (W v:a) need(v==(f.square+x-z*y)%p,"arithmetic subtraction mismatch");
            }
        }
        const int n=9;
        const int a[n][n]={{0,0,70,0,0,0,36,0,0},{-79,-21,72,-31,-72,-86,0,0,0},
         {-1,92,0,0,0,0,38,-8,0},{60,0,0,93,-43,-59,0,-81,10},{0,-40,0,61,0,0,100,-32,22},
         {39,0,0,0,0,0,89,-30,-63},{-8,0,0,65,0,-48,0,0,0},{-62,0,0,0,0,0,0,-43,84},
         {-46,39,0,-72,0,0,0,-18,-60}};
        for (int panel=1;panel<=9;panel++) {
            Core c; c.n=n;c.prefactor=1;c.a.resize(n*n);
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)c.a[n*i+j]=f.cast(a[i][j]);
            W d=mod_det(c,f,panel);
            need(d==W(565309)==(p==W(1048573)),"fixed nine-by-nine panel regression");
        }
        const int b[3][3]={{0,-6,-27},{-18,-11,0},{-76,-87,-89}};
        for (int panel=1;panel<=8;panel++) {
            Core c; c.n=3;c.prefactor=1;c.a.resize(9);
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)c.a[3*i+j]=f.cast(b[i][j]);
            W d=mod_det(c,f,panel);
            W expected=1;
            for (int value : {-18,-6,-89}) expected=expected*f.cast(value)%p;
            need(d==expected,"fixed three-by-three panel regression");
        }
    }
    std::cout<<"NATIVE_ARITHMETIC_AND_FIXED_PANELS_OK\n";
    return 0;
} catch (const std::exception &e) {std::cerr<<e.what()<<'\n';return 1;}
