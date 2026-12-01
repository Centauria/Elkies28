default(realprecision,60);
f=64023127168000*x^3 + 10309553525987840512490787747*x^2 - 3858878002265332645698861066081585182608*x - 69043295714402138353376748510210837676894689434302674;
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
/*
Splits the binary cubic form modulo each rational prime; no nfinit/bnfinit/class-group run.
For p not dividing D, 0/1/3 finite roots give 3 / (1+2) / 1 factor types.
At p=5,7,11,13 the vanishing leading coefficient adds the degree-one factor at infinity.
The only ramified p<=200440 are 2,17,19,48463 (the loop rejects any other).
Their homogeneous mod-p forms each have two distinct linear factors, hence two norm-p primes;
see report.md for these four displayed factorizations and the numerical-certificate limitation.
*/
norms=List();
addnorm(N)=listput(norms,N);
addp(p)=if(D%p==0,if(p==2||p==17||p==19||p==48463,addnorm(p);addnorm(p),error("unhandled ramified prime")),if(pollead(f)%p==0,R=polrootsmod(f,p);if(#R==2,addnorm(p);addnorm(p);addnorm(p),if(#R==0,addnorm(p);addnorm(p^2),error(["lead-zero pattern",p,R]))),R=polrootsmod(f,p);if(#R==3,addnorm(p);addnorm(p);addnorm(p),if(#R==1,addnorm(p);addnorm(p^2),if(#R==0,addnorm(p^3),error(["root pattern",p,R]))))));
forprime(p=2,200440,addp(p));
small=0;for(j=1,#norms,if(norms[j]<=200440,small++));print("prime ideals over rational primes <=200440 (#norm<=200440) = ",#norms," (",small,")");
DK=log(D)-3*(Euler+log(8*Pi))-3*Pi/2;
evalS(T)=lt=log(T);S=-(3*Pi^2/2+3*4*Catalan)/lt;for(j=1,#norms,N=norms[j];q=N;while(q<T,S+=2*log(N)/sqrt(q)*(1-log(q)/lt);q*=N));S-DK;
for(k=1,3,T=[200438,200439,200440][k];print("T=",T," S-D=",evalS(T)));
quit
