/* Unramified companion control; discriminant -23 has neither 2 nor 3 ramified. */
default(nbthreads,1);
default(parisize,67108864);
nf=nfinit(x^3-x-1);
if(nf.disc!=-23,quit(1));
A=idealhnf(nf,6);
F=idealfactor(nf,A,3);
print("LIM_3_FACTORS=",F);
if(matsize(F)!=[1,2],quit(1));
if(F[1,1][1]!=2 || F[1,2]!=1,quit(1));
if(F[1,1][1]>=3,quit(1));
if(idealfactorback(nf,F)!=idealhnf(nf,2),quit(1));
print("STRICT_LIMIT_UNRAMIFIED_CONTROL_PASS p2_included p3_excluded exponent1_at_two factorback_ideal2");
