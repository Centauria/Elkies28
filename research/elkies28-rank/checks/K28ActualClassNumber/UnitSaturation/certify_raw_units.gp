/* Exact all-prime-ideal unit authentication; no BNF or class-number call.
 * Full per-row HNF authenticates individual fractional ideals.  For each
 * rational prime, the weighted norm balance rules out hidden f>=2 branches;
 * the complete weighted f=1 map then determines the whole principal ideal.
 * This requires both maps E and N: neither is a commented-out inference.
 */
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
E3=Map();E4=Map();W3=Map();W4=Map();N3=Map();N4=Map();cur=3;
assignweight(k,j,w)={
 if(cur!=k,error("weight_family"));
 if(type(w)!="t_INT" || w==0,error("weight_not_nonzero_integer",k,j,type(w)));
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
accumNorm3(p,n)={my(old);if(mapisdefined(N3,p,&old),mapput(N3,p,old+n),mapput(N3,p,n));};
accumNorm4(p,n)={my(old);if(mapisdefined(N4,p,&old),mapput(N4,p,old+n),mapput(N4,p,n));};
{
 my(a,b,dn,rel,Q,w3,w4,n3,n4,F,Ps,p,PP,q,v,i,ii,iii,k,z);
 for(ii=1,#S,
  i=S[ii];a=V[i+1][1];b=V[i+1][2];dn=V[i+1][4];rel=a+b*iso;Q=Z;
  if(a==0&&b==0,error("zero_literal_relation",i));
  if(nfeltnorm(K,rel)!=V[i+1][3]/dn,error("norm",i));
  w3=0;w4=0;if(mapisdefined(W3,i,&z),w3=z);if(mapisdefined(W4,i,&z),w4=z);
  F=factor(abs(V[i+1][3]))[,1]~;Ps=Set(concat(F,concat(J,factor(dn)[,1]~)));
  for(iii=1,#Ps,
   p=Ps[iii];PP=idealprimedec(K,p);n3=0;n4=0;
   for(k=1,#PP,
    q=PP[k];
    if(q.e!=q[3]||q.f!=q[4]||q.p!=p||idealnorm(K,q)!=p^q.f,error("semantics",p,k));
    v=nfeltval(K,rel,q);
    if(denominator(v)!=1,error("principal_valuation_not_integer",i,p,k));
    if(q.f==1&&v!=0,Q=idealmul(K,Q,idealpow(K,q,v)));
    accum3(p,k,v*w3);accum4(p,k,v*w4);
    n3=n3+q.f*v*w3;n4=n4+q.f*v*w4;
   );
   accumNorm3(p,n3);accumNorm4(p,n4);
  );
  /* Each unlisted degree-two valuation vanishes by the full HNF. */
  if(idealhnf(K,nfalgtobasis(K,rel))!=Q,error("literal_hnf",i));
  if(ii%5000==0,print("RAW_PROGRESS ",ii));
 );
 if(#E3!=119589||#E4!=119589,error("incomplete_derived_row_branch_coverage"));
 print("ALL_PRIME_BRANCHES_COUNTED ",#E3," ",#E4);
}
{
 my(keys,z);
 keys=Vec(E3);
 for(k=1,#keys,z=mapget(E3,keys[k]);if(z!=0,error("raw3_nonzero",keys[k])));
 keys=Vec(E4);
 for(k=1,#keys,z=mapget(E4,keys[k]);if(z!=0,error("raw4_nonzero",keys[k])));
}
{
 my(keys,z,p);
 keys=Vec(N3);for(k=1,#keys,p=keys[k];z=mapget(N3,p);if(z!=0,error("weighted_norm_u3_nonzero",p,z)));
 keys=Vec(N4);for(k=1,#keys,p=keys[k];z=mapget(N4,p);if(z!=0,error("weighted_norm_u4_nonzero",p,z)));
 if(#N3==0||#N4==0,error("missing_weighted_norm_balance"));
 print("WEIGHTED_RATIONAL_PRIME_NORM_BALANCES_ZERO ",#N3," ",#N4);
}
print("RAW_ALL_BRANCH_UNIT_CERTIFICATION_COMPLETE ",#E3," ",#E4);
print("VERIFIED_PRINCIPAL_IDEALS_ARE_O_K_NO_OMITTED_F_TWO_COMPONENT");
print("NOT_YET full saturation actual unit index true regulator classNumber or ordinary generation");
quit;
