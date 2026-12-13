/* Same unramified field, with algebraic-number input as in the official example. */
default(nbthreads,1);
default(parisize,67108864);
nf=nfinit(x^3-x-1);
if(nf.disc!=-23,quit(1));
F=idealfactor(nf,6,3);
print("SCALAR_INPUT_LIM_3_FACTORS=",F);
if(matsize(F)!=[1,2],quit(1));
if(F[1,1][1]!=2 || F[1,2]!=1 || F[1,1][1]>=3,quit(1));
if(idealfactorback(nf,F)!=idealhnf(nf,2),quit(1));
print("SCALAR_STRICT_LIMIT_CONTROL_PASS p2_included p3_excluded factorback_ideal2");
