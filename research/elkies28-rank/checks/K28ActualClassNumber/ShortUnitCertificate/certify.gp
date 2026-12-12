default(breakloop,0);default(factor_proven,1);default(nbthreads,1);
h=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
c=64023127168000;k=3436517841995946837496929249;
primesList=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
if(prod(i=1,#primesList,isprime(primesList[i]))!=1||4*prod(i=1,#primesList,primesList[i])!=D,error("unverified D"));
K=nfinit([h,primesList]);t=Mod(x,h);al=-(t+k)/c;
if(K.disc!=D||K.index!=c||K.sign!=[3,0]||nfcertify(K)!=[],error("maximal order check"));
W=readvec("raw-unit-input.txt");
{my(E=Map(),J=Set(factor(c)[,1]~),last=-1,co=0);
 if(#W!=78455,error("wrong support"));
 for(i=1,#W,
  my(d=W[i],a=d[2],b=d[3],num=d[4],den=d[5],e=d[6],g=d[7],r=a+b*al,Q=idealhnf(K,1),P);
  if(#d!=7||d[1]<=last||d[1]>=149155||!e||!g,error("index/weight",i));last=d[1];
  if(!r||nfeltnorm(K,r)!=num/den,error("norm",i));
  P=Set(concat(J,Vec(factor(abs(num*den))[,1])));
  for(j=1,#P,
   my(p=P[j],B=idealprimedec(K,p),nv=0);
   for(l=1,#B,
    my(q=B[l],v=nfeltval(K,r,q),key=p*4+l,z);
    if(q.p!=p||idealnorm(K,q)!=p^q.f,error("prime ideal norm"));
    nv+=v*q.f;
    if(v,co++;Q=idealmul(K,Q,idealpow(K,q,v));if(!mapisdefined(E,key,&z),z=[0,0]);mapput(E,key,z+v*[e,g]));
   );
   if(nv!=valuation(num/den,p),error("missing places",i,p));
  );
  if(idealhnf(K,nfalgtobasis(K,r))!=Q,error("principal HNF",i));
 );
 my(keys=Vec(E));for(i=1,#keys,if(mapget(E,keys[i])!=[0,0],error("nonzero valuation",keys[i])));
 print("SHORT_UNIT_ALL_FINITE_PLACES_VANISH support=",#W," nonzero valuations=",co," union=",#E);
}
quit;
