/* Official-documentation semantics control: lim is the strict rational-prime bound. */
default(nbthreads,1);
default(parisize,67108864);
nf=nfinit(x-2);
A=idealhnf(nf,12);
F=idealfactor(nf,A,3);
print("LIM_3_FACTORS=",F);
if(matsize(F)!=[1,2],quit(1));
if(F[1,1][1]!=2 || F[1,2]!=2,quit(1));
if(F[1,1][1]>=3,quit(1));
if(idealfactorback(nf,F)!=idealhnf(nf,4),quit(1));
print("STRICT_LIMIT_CONTROL_PASS p2_included p3_excluded exponent2_at_two factorback_ideal4");
