default(parisizemax,1000000000);
default(parisize,256000000);
h=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
K=nfinit([h,P]);
if(K.disc!=D,error("wrong field discriminant"));
big=[20650099,315574902691581877528345013999136728634663121,376018840263193489397987439236873583997122096511452343225772113000611087671413];
for(j=1,#big,p=big[j]; print("BIG_PRIME ",p); fac=factormod(h,p); print("modular factors = ",fac); for(i=1,matsize(fac)[1],F=fac[i,1]; mult=fac[i,2]; if(poldegree(F)==1 && mult==2, r=lift(-polcoeff(F,0)); if(Mod(subst(h,x,r),p)!=0 || Mod(subst(deriv(h),x,r),p)!=0,error("not repeated root")); print("repeated_root_digits = ",#digits(r)," multiplicity = ",mult); rel=x-r; N=nfeltnorm(K,rel); print("norm_equals_neg_eval = ",N==-subst(h,x,r)," norm_digits = ",#digits(abs(N))); PP=idealprimedec(K,p); vals=vector(#PP,k,nfeltval(K,rel,PP[k])); print("local_degrees = ",vector(#PP,k,PP[k][4])," valuations = ",vals); rem=abs(N); for(k=1,#PP,rem/=p^(PP[k][4]*vals[k])); if(denominator(rem)!=1,error("norm normalization was nonintegral")); rem=numerator(rem); print("normalized_residual_norm = ",rem," residual_digits = ",#digits(rem)); cof=factor(rem,1202639); print("bounded_factorization = ",cof); ) ) );

quit;
