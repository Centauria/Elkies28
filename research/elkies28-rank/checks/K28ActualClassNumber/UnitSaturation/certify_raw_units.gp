/* Exact all-prime-ideal unit authentication; no BNF or class-number call. */
default(nbthreads,1);
default(parisizemax,1200000000);
default(parisize,536870912);
default(factor_proven,1);

if(version() != [2,18,1], error("requires exact reviewed PARI/GP 2.18.1 semantics"));
default(breakloop,0);
f=64023127168000*x^3+10309553525987840512490787747*x^2-3858878002265332645698861066081585182608*x-69043295714402138353376748510210837676894689434302674;
h=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
K=nfinit([h,P]);
if(K.disc!=D,error("wrong_disc"));
if(K.sign!=[3,0] || K.index!=64023127168000,error("wrong_real_field_or_index"));
if(nfcertify(K)!=[],error("nf_uncertified"));
iso=nfisisom(f,h)[1];
if(Mod(subst(f,x,iso),h)!=0,error("iso"));
if(iso!=-(x+3436517841995946837496929249)/64023127168000,error("wrong_raw_alpha"));
Z=idealhnf(K,1);
J=Set(factor(64023127168000)[,1]~);
V=readvec("RelationInput.txt");
S=readvec("support.gp")[1];
if(#V!=149155||#S!=78263,error("input"));
E3=Map();E4=Map();W3=Map();W4=Map();cur=3;
assignweight(k,j,w)={
 if(cur!=k,error("weight_family"));
 if(k==3,
  if(mapisdefined(W3,j),error("duplicate_weight"));
  mapput(W3,j,w),
  if(k!=4,error("weight_family"));
  if(mapisdefined(W4,j),error("duplicate_weight"));
  mapput(W4,j,w)
 );
};
loadWeights()={cur=3;for(part=1,8,A=readvec(Str("valuation-auth/v3-0",part,".gp")));cur=4;for(part=1,8,A=readvec(Str("valuation-auth/v4-0",part,".gp")));if(#W3!=78261||#W4!=78262,error("weight_size"));};
loadWeights();
if(Vec(S)!=S||Set(Vec(S))!=S,error("support_order"));
if(Set(concat(Vec(W3),Vec(W4)))!=S,error("wrong_weight_support"));
print("RAW_UNIT_INPUT_COUNTS ",#W3," ",#W4," ",#S);
accum3(p,k,n)={my(old);if(mapisdefined(E3,p*3+k,&old),mapput(E3,p*3+k,old+n),mapput(E3,p*3+k,n));};
accum4(p,k,n)={my(old);if(mapisdefined(E4,p*3+k,&old),mapput(E4,p*3+k,old+n),mapput(E4,p*3+k,n));};
{
 my(a,b,dn,rel,Q,w3,w4,F,Ps,p,PP,q,v,i,ii,iii,k,z);
 for(ii=1,#S,
  i=S[ii];a=V[i+1][1];b=V[i+1][2];dn=V[i+1][4];rel=a+b*iso;Q=Z;
  if(nfeltnorm(K,rel)!=V[i+1][3]/dn,error("norm",i));
  w3=0;w4=0;if(mapisdefined(W3,i,&z),w3=z);if(mapisdefined(W4,i,&z),w4=z);
  F=factor(abs(V[i+1][3]))[,1]~;Ps=Set(concat(F,J));
  for(iii=1,#Ps,
   p=Ps[iii];PP=idealprimedec(K,p);
   for(k=1,#PP,
    q=PP[k];
    if(q.e!=q[3]||q.f!=q[4]||idealnorm(K,q)!=p^q.f,error("semantics",p,k));
    v=nfeltval(K,rel,q);
    if(q.f==1&&v!=0,Q=idealmul(K,Q,idealpow(K,q,v)));
    accum3(p,k,v*w3);accum4(p,k,v*w4);
   );
  );
  /* all other prime valuations vanish by this full fractional-ideal HNF */
  if(idealhnf(K,nfalgtobasis(K,rel))!=Q,error("literal_hnf",i));
  if(ii%5000==0,print("RAW_PROGRESS ",ii));
 );
 print("ALL_PRIME_BRANCHES_COUNTED ",#E3," ",#E4);
}
{
 my(keys,z);
 keys=Vec(E3);
 for(k=1,#keys,z=mapget(E3,keys[k]);if(z!=0,error("raw3_nonzero",keys[k])));
 keys=Vec(E4);
 for(k=1,#keys,z=mapget(E4,keys[k]);if(z!=0,error("raw4_nonzero",keys[k])));
}
print("RAW_ALL_BRANCH_UNIT_CERTIFICATION_COMPLETE ",#E3," ",#E4);
print("NOT_YET full saturation actual unit index true regulator classNumber or ordinary generation");
quit;
