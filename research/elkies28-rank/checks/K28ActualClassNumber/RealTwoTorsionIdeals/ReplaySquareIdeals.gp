/* Exact primary full raw principal valuations for the literal W rows.
   No BNF, GRH, ordinary class-group routines, /dn normalization or selected-column shortcut. */
default(breakloop,0);default(nbthreads,1);default(parisize,512000000);
default(parisizemax,1200000000);default(factor_proven,1);
if(version()!=[2,18,1],error("version"));
H=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
F=64023127168000*x^3+10309553525987840512490787747*x^2-3858878002265332645698861066081585182608*x-69043295714402138353376748510210837676894689434302674;
C1=64023127168000;C1P=Vec(factor(C1)[,1]);
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
K=nfinit([H,P]);if(K.disc!=D || K.index!=C1 || K.sign!=[3,0],error("nf_literal"));
if(nfcertify(K)!=[],error("nf_certify"));
iso=nfisisom(F,H)[1];if(iso!=-(x+3436517841995946837496929249)/C1,error("raw_isomorphism"));
if(Mod(subst(F,x,iso),H)!=0,error("raw_isomorphism_root"));
eta5=(x^2+x-2)/125;T=11892007357378089828167827087015432741291999003664280001;
etaX=(x^2-3436517841995946837496929249*x-2*T)/C1;
qB=-716769199257024818225650967991032195887590641450968268435481292171614262123762699;
qC=614649976825565933708049955958278526362621584238520490726291661485598276563628646397559416973410799816935462660533107361;
if(Mod(etaX,H)^3+Mod(etaX,H)^2+qB*Mod(etaX,H)+qC!=0,error("etaX_exact_cubic"));
delta=(x^2+28726466206751*x+16167499087998)/C1;
deltaB=-1114472961575854947295269276311470353946082;
deltaA=310512495520912546005841277893131876111513812669920995845843572691359596740191106346;
deltaC=-25456394134274919537573492454230228076376500486824924312982520162986041456394418592780004607944612123051664380783411984561140;
if(Mod(delta,H)^3+deltaB*Mod(delta,H)^2+deltaA*Mod(delta,H)+deltaC!=0,error("delta_exact_cubic"));
base="@@PREPARED_DIR@@/";
/* ROOT_AND_LITERAL_MODEL_END */
V=readvec(Str(base,"rows.gp"));C=readvec(Str(base,"rowcsrs.gp"));
R=readvec(Str(base,"roots.gp"));S=readvec(Str(base,"specials.gp"));
if(#V!=#C || #R!=92928 || #S!=17,error("input_shapes"));
if(#V!=73924,error("literal_weight_used_rows",#V));
rawDrops=[0,5,11,14,15,16,17,18,20,21,22,24,25,26,27,28,29,30,32,33];
ByPrime=Map();BySpecial=Map();
loadlabels()={my(ll,d,p,expected_raw,anylabels,pk);
for(n=1,#R,d=R[n];p=d[2];
 if(n<=4884,expected_raw=n+14,expected_raw=n+16);
 if(#d!=4 || d[1]!=expected_raw || d[3]<0 || d[3]>=p,error("source_row_alignment",n,d));
 if(Mod(subst(H,x,d[4]),p)!=0,error("literal_translated_root_mod_p",d));
 if((-(C1*d[3]+3436517841995946837496929249)-d[4])%p!=0,error("raw_translated_model_change",d));
 if(!mapisdefined(ByPrime,p),mapput(ByPrime,p,List()));
 ll=mapget(ByPrime,p);listput(ll,[d[1],d[3],d[4]]);mapput(ByPrime,p,ll);
);
for(n=1,#S,d=S[n];p=d[2];
 if(!mapisdefined(BySpecial,p),mapput(BySpecial,p,List()));
 ll=mapget(BySpecial,p);listput(ll,d);mapput(BySpecial,p,ll);
);
if(#BySpecial!=9 || #Vec(mapget(BySpecial,2))!=2 || #Vec(mapget(BySpecial,3))!=3 || #Vec(mapget(BySpecial,5))!=3 || #Vec(mapget(BySpecial,17))!=2 || #Vec(mapget(BySpecial,19))!=2 || #Vec(mapget(BySpecial,48463))!=2,error("special_label_counts"));
anylabels=0;pk=Vec(ByPrime);for(pi=1,#pk,p=pk[pi];anylabels+=#Vec(mapget(ByPrime,p)));
if(anylabels!=#R,error("ordinary_label_counts",anylabels,#R));
};
loadlabels();
sourcegen(e)={
 my(raw,kind,r);raw=e[1];kind=e[2];r=e[3];
 if(kind=="theta",return(x+r));
 if(kind=="beta",return(x-r)); /* Special thetaColumn uses the translated root. */
 if(kind=="eta5",return(eta5+r));
 if(kind=="etaX",return(etaX+r));
 if(kind=="delta",return(delta+r));
 error("unknown_source_kind",kind,r);
};
PC=Map(); bankvi=0; fullvalidatecache=1;
getbranches(p)={
 my(B,PP,candidates,g,d,k,j,matched,q,gg,ss,e,vv);
 if(mapisdefined(PC,p),return(mapget(PC,p)));
 PP=idealprimedec(K,p);B=vector(#PP);
 for(k=1,#PP,q=PP[k];
  if(q.e!=q[3] || q.f!=q[4] || q.p!=p || idealnorm(K,q)!=p^q.f,error("maximal_ideal_semantics",p,k));
  matched=-1;
  if(q.f==1,
   candidates=List();
   if(mapisdefined(ByPrime,p),gg=Vec(mapget(ByPrime,p));
    for(j=1,#gg,d=gg[j];g=iso-d[2];
     if(nfeltval(K,x-d[3],q)>0 && idealadd(K,idealhnf(K,p),nfalgtobasis(K,x-d[3]))==idealhnf(K,q),
      listput(candidates,["Datum_theta_root",d[1],d[2],nfeltval(K,g,q)]));
    );
   );
   if(mapisdefined(BySpecial,p),ss=Vec(mapget(BySpecial,p));
    for(j=1,#ss,d=ss[j];e=[d[1],d[3],d[4]];g=sourcegen(e);
     if(nfeltval(K,g,q)>0,
      listput(candidates,[d[3],d[1],d[4],nfeltval(K,g,q)]));
    );
   );
   if(#candidates!=1,error("source_branch_cardinality",p,k,Vec(candidates),q));
   d=candidates[1];matched=d[2];
   if(fullvalidatecache && bankvi<=3,
    print("ROOT_SOURCE_MEMBER raw=",matched," p=",p," GPindex=",k,
          " type=",d[1]," root_or_eta0=",d[3]," genval=",d[4]," e/f=",q.e,"/",q.f," qgen=",q.gen);bankvi++;
   );
  );
  B[k]=[q,matched,p,k];
 );
 mapput(PC,p,B);return(B);
};
Seen=Map();Es=vector(20,t,Map());lastms=gettime();
accumbranch(p,k,t,wi,v)={
 my(key,old,newval,em);key=p*4+k;
 if(k<1||k>3||key%4!=k,print("ACCUMBAD p=",p," k=",k," t=",t," wi=",wi," v=",v," key=",key,"save_i=",save_i);error("accumbranch_key"));
 if(mapisdefined(Es[t],key,&old),newval=old+v*wi,newval=v*wi);em=Es[t];
 mapput(em,key,newval);Es[t]=em;
};
run()={
 my(i,d,expected,z,ws,np,pp,B,q,v,w,Q,A,e,p,k,normv,sumv,pn);
 for(ii=1,#V,
  d=V[ii];expected=C[ii];if(#d!=25 || d[1]!=expected[1] || d[1]<0,error("row_alignment",ii));
  i=d[1];if(ii>1 && i<=V[ii-1][1],error("ordered_rows",ii));
  z=d[2]+d[3]*iso;if(z==0,error("zero_input",i));
  if(nfeltnorm(K,z)!=d[4]/d[5],error("literal_norm",i));
  ws=vector(20,t,d[t+5]);Q=idealhnf(K,1);A=Map();
  np=Set(concat(Vec(factor(abs(d[4]))[,1]),C1P));
  for(ip=1,#np,p=np[ip];B=getbranches(p);sumv=0;
   for(k=1,#B,q=B[k][1];v=nfeltval(K,z,q);
    if(denominator(v)!=1,error("fractional_principal_exponent",i,p,k,v));
    sumv+=q.f*v;
    if(v!=0,
     Q=idealmul(K,Q,idealpow(K,q,v));
     for(t=1,20,if(ws[t]!=0,save_i=i;accumbranch(p,k,t,ws[t],v)));
     if(B[k][2]>=0,mapput(A,B[k][2],v));
    );
   );
   /* Norm exponents include every f=2 or f=3 branch, never discarding f=2. */
   pn=valuation(nfeltnorm(K,z),p);
   if(sumv!=pn,error("all_branch_norm_cover",i,p,sumv,pn));
  );
  er=expected[2];
  for(j=1,#er,e=er[j];if(!mapisdefined(A,e[1],&vv) || vv!=e[2],error("raw_csr_valuation",i,e,A)));
  if(#A!=#er,error("unlisted_raw_column",i,A,er));
  AKeys=Vec(A);for(j=1,#AKeys,mapput(Seen,AKeys[j],1));
  if(idealhnf(K,nfalgtobasis(K,z))!=Q,error("complete_principal_hnf",i));
  if(ii%1000==0,print("FULL_PROGRESS ",ii," last_row=",i," branches=",#PC,
                       " aggregate_keys=",#E," rawcols_seen=",#Seen," live_ms=",gettime()," delta_ms=",gettime()-lastms);lastms=gettime());
 );
};

sourcecol(p,key)={
 my(k,B);k=key%4;if(p*4+k!=key,error("sourcecol_decode",p,key));
 B=getbranches(p);if(k<1||k>#B,error("sourcecol_bounds",p,key));B[k][2];
};
/* PUBLIC_REPLAY_TABLE_DIRECTORY */
replaybase="@@TABLE_DIR@@/";
replayout="@@OUTPUT_DIR@@/";
addmap(m,key,v)={my(old);if(mapisdefined(m,key,&old),old+=v,old=v);mapput(m,key,old);return(m);};
accumliteralweighted(p,k,t,wi,v)={
 my(key,ev);key=p*4+k;
 if(mapisdefined(G,key,&ev),if(#ev!=20,error("recomputed_width")),ev=vector(20));
 ev[t]+=wi*v;mapput(G,key,ev);
};
replay_main()={

write(Str(replayout,"phase-00-built.txt"),"INSTRUMENTED_BUILD_NOT_CERTIFICATE");
A=readvec(Str(replaybase,"aggregate.gp"));
HalfRows=readvec(Str(replaybase,"half.gp"));
if(#A<20||#HalfRows<20,error("empty_or_partial_export",#A,#HalfRows));
T=Map();TV=vector(20,t,Map());NV=vector(20,t,Map());FNV=vector(20,t,Map());QT=Map();HalfKeys=Map();

for(i=1,#A,d=A[i];
 if(#d!=4||type(d)!="t_VEC",error("aggregate_row_shape",i));
 p=d[1];k=d[2];col=d[3];vals=d[4];
 if(type(p)!="t_INT"||p<=1||!isprime(p)||type(k)!="t_INT"||k<1||k>3||type(col)!="t_INT"||col< -1||col>=92945||type(vals)!="t_VEC"||#vals!=20,error("typed_aggregate",i));
 for(t=1,20,if(type(vals[t])!="t_INT",error("typed_aggregate_component",i,t,vals[t])));
 B=getbranches(p);if(k<1||k>#B,error("wrong_GP_index",i,p,k));q=B[k][1];
 if(B[k][2]!=col||B[k][3]!=p||B[k][4]!=k||q.p!=p||q.e!=q[3]||q.f!=q[4]||idealnorm(K,q)!=p^q.f,error("source_branch_rebound",i,p,k,col));
 key=p*4+k;if(key<9||floor(key/4)!=p||key%4!=k||mapisdefined(T,key),error("duplicate_or_noncanonical_branch",i,p,k));
 mapput(T,key,vals);mapput(QT,key,q);
);
for(i=1,#HalfRows,d=HalfRows[i];
 if(#d!=4||type(d)!="t_VEC",error("half_row_shape",i));
 p=d[1];k=d[2];col=d[3];vals=d[4];key=p*4+k;
 if(type(p)!="t_INT"||type(k)!="t_INT"||type(col)!="t_INT"||type(vals)!="t_VEC"||#vals!=20||!mapisdefined(T,key,&full),error("half_source_or_shape",i));
 if(floor(key/4)!=p||key%4!=k||mapisdefined(HalfKeys,key),error("half_noncanonical_or_duplicate_key",i,p,k,key));
  B=getbranches(p);if(k<1||k>#B||B[k][2]!=col,error("half_source_branch_disagreement",i,p,k,col));
  mapput(HalfKeys,key,1);
 for(t=1,20,
  if(type(vals[t])!="t_INT"||full[t]%2!=0||vals[t]!=full[t]/2,error("full_half_disagreement",i,t));
 );
);
if(#T!=#A||#HalfRows!=#A||#HalfKeys!=#T,error("incomplete_or_duplicate_half_rows",#A,#HalfRows,#T,#HalfKeys));
write(Str(replayout,"phase-02-source-half-rebound.txt"),Str("source_keys=",#T," HalfKeys=",#HalfKeys," aggregate_records=",#A));
keys=Vec(T);
for(i=1,#keys,key=keys[i];vals=mapget(T,key);q=mapget(QT,key);
 for(t=1,20,
  if(mapisdefined(TV[t],key,&ov),ov+=vals[t],ov=vals[t]);mapput(TV[t],key,ov);
  normval=q.f*vals[t];
  if(mapisdefined(NV[t],q.p,&nv),nv+=normval,nv=normval);mapput(NV[t],q.p,nv);
  if(vals[t]!=0&&vals[t]/2!=0,
   normval=q.f*vals[t]/2;
   if(mapisdefined(FNV[t],q.p,&hv),hv+=normval,hv=normval);mapput(FNV[t],q.p,hv);
  );
 );
 if(i%1000==0,write(Str(replayout,"table-vector-progress.txt"),Str("table_index ",i," G_has_not_started=uninitialized prepared_table_keys=",#T)));
);
write(Str(replayout,"phase-03-table-vector-complete.txt"),Str("Tkeys=",#T," HalfKeys=",#HalfKeys," literal_rows_pending=",#V));
/* PUBLIC_LITERAL_G_INIT */
G=Map();

/* Recompute the complete literal principal ideal per used row and accumulate
 * the weighted exponents independently of A's numerical values. Every norm
 * branch, including f>=2, is included. No dense weighted field product is made. */
write(Str(replayout,"phase-04-start-literal.txt"),"literal full row checks begin");
for(ii=1,#V,d=V[ii];
 if(type(d)!="t_VEC"||#d!=25||d[1]!=C[ii][1]||d[1]<0||d[1]>=149155,error("literal_input_row_shape",ii));
 if(ii>1&&d[1]<=V[ii-1][1],error("literal_input_not_ordered",ii));
 z=d[2]+d[3]*iso;if(z==0,error("literal_nonzero_required",ii));
 if(nfeltnorm(K,z)!=d[4]/d[5],error("literal_NF_norm",ii));
 for(t=1,20,w=d[t+5];if(type(w)!="t_INT"||w<0||w>3,error("literal_weight_type",ii,t,w)));
 Q=idealhnf(K,1);RowA=Map();
 np=Set(concat(Vec(factor(abs(d[4]))[,1]),C1P));
 for(ip=1,#np,p=np[ip];B=getbranches(p);normsum=0;
  for(k=1,#B,q=B[k][1];v=nfeltval(K,z,q);
   if(denominator(v)!=1,error("replayed_fractional_exponent",ii,p,k,v));
   normsum+=q.f*v;
   if(v!=0,
    Q=idealmul(K,Q,idealpow(K,q,v));
    for(t=1,20,w=d[t+5];if(w!=0,accumliteralweighted(p,k,t,w,v)));
    if(B[k][2]>=0,mapput(RowA,B[k][2],v));
   );
  );
  if(normsum!=valuation(d[4]/d[5],p),error("replayed_all_degree_norm_cover",ii,p,normsum));
 );
 er=C[ii][2];
 for(j=1,#er,e=er[j];if(!mapisdefined(RowA,e[1],&actualv)||actualv!=e[2],error("replayed_literal_CSR",ii,e)));
 if(#RowA!=#er,error("replayed_unlisted_raw_column",ii));
 if(idealhnf(K,nfalgtobasis(K,z))!=Q,error("replayed_literal_complete_HNF",ii));
 if(ii%1000==0,write(Str(replayout,"literal-progress.txt"),Str("literal_index ",ii," actual_row ",d[1]," Gkeys ",#G));print("REPLAY_LITERAL_COMPLETE_ROWS ",ii," actual_row=",d[1]," recomputed_keys=",#G));
);
write(Str(replayout,"phase-05-literal-loop-complete.txt"),Str("literal_rows=",#V," recomputed_G_keys=",#G," source_T_keys=",#T));
if(Vec(G)!=Vec(T),error("emitted_vs_recomputed_branch_set",setminus(Vec(G),Vec(T)),setminus(Vec(T),Vec(G))));
keys=Vec(G);
for(i=1,#keys,d=mapget(G,keys[i]);v=mapget(T,keys[i]);if(d!=v,error("emitted_vs_recomputed_complete_weighted_valuation",keys[i],d,v)););
print("REPLAY_ALL_LITERAL_ROW_HNF_NORMS_AND_WEIGHTED_BRANCH_VALUES_EXACT rows=",#V," branches=",#G);
/* Independent sparse raw mod-4 matrix product for the actually used rows. */
for(t=1,20,MI=Map();
 for(ii=1,#V,w=V[ii][t+5];if(w!=0,ee=C[ii][2];
  for(j=1,#ee,e=ee[j];if(#e!=2||e[1]<0||e[1]>=92945||e[2]==0,error("literal_CSR",ii,e));
   if(mapisdefined(MI,e[1],&rv),rv+=w*e[2]%4,rv=w*e[2]%4);mapput(MI,e[1],rv);
  );
 ));
 raw_keys=Vec(MI);
 for(j=1,#raw_keys,key=raw_keys[j];v=mapget(MI,key)%4;
  if(type(v)!="t_INT"||(key==rawDrops[t]&&v!=2)||(key!=rawDrops[t]&&v!=0),error("raw_mod4_identity",t,key,v));
 );
 print("REPLAY_RAW_MOD4_EXACT t=",t," selector=",rawDrops[t]);
);
/* Reconstruct literal NN/dn exponents independently of the source branch pool. */
PN=vector(20,t,Map());
for(ii=1,#V,d=V[ii];
 np=Set(concat(Vec(factor(abs(d[4]))[,1]),C1P));
 for(t=1,20,w=d[t+5];if(w!=0,
  for(k=1,#np,p=np[k];if(mapisdefined(PN[t],p,&pv),pv+=w*valuation(d[4]/d[5],p),pv=w*valuation(d[4]/d[5],p));mapput(PN[t],p,pv););
 ));
);
write(Str(replayout,"replay-summary.tsv"),"# zero_based_t rawDrop rationalPrime GPindex fullValuationAtSelector otherRawNonzeroBranches outsideFamilyNonzeroBranches ordinaryClassConclusion");
write(Str(replayout,"selector-source-ideals.tsv"),"# zero_based_t rawColumn rationalPrime GPindex ramification residueDegree norm genuineSourceRootMembership primeIdealHNF");
squarecount=0;purecount=0;
for(t=1,20,
 pkeys=Set(concat(Vec(TV[t]),Vec(PN[t])));
 for(ii=1,#pkeys,p=pkeys[ii];v=0;nv=0;
  if(mapisdefined(NV[t],p,&z),v=z);if(mapisdefined(PN[t],p,&z),nv=z);
  if(v!=nv,error("weighted_ideal_vs_literal_norm",t,p,v,nv));
 );
 others=0;out=0;vsel=0;sp=0;sk=0;selectorkey=0;otherexponents=Map();
 for(n=1,#R,if(R[n][1]==rawDrops[t],sp=R[n][2]));
 for(n=1,#S,if(S[n][1]==rawDrops[t],sp=S[n][2]));
 if(sp==0,error("literal_drop_has_no_source",t,rawDrops[t]));
 B=getbranches(sp);
 for(k=1,#B,if(B[k][2]==rawDrops[t],
  if(sk!=0,error("selector_not_unique"));sk++;selectorkey=sp*4+k;
  write(Str(replayout,"selector-source-ideals.tsv"),Str(t-1," ",rawDrops[t]," ",sp," ",k," ",B[k][1].e," ",B[k][1].f," ",idealnorm(K,B[k][1])," ",B[k]," ",idealhnf(K,B[k][1])));
 ));
 if(sk!=1||selectorkey==0,error("selector_root_not_unique",t,rawDrops[t],sk));
 keys=Vec(TV[t]);
 for(ii=1,#keys,key=keys[ii];p=floor(key/4);k=key%4;
  if(p*4+k!=key||k<1||k>3,error("key_decode",t,key));
  v=mapget(TV[t],key);q=mapget(QT,key);col=0;
  if(mapisdefined(QT,key,&q),col=if(q.f==1,sourcecol(p,key),-1),error("half_source_not_ordinary_GP_prime",t,key));
  if(v%2!=0,error("incomplete_evenness",t,p,k,v));
  /* Full half exponent vectors are already exported exactly. The Python
   * splitter will group them by t without GP file-open-per-record overhead. */
  if(v!=0&&col==rawDrops[t],if(key!=selectorkey,error("selector_key_disagreement",t,key,selectorkey));vsel+=v);
  if(v!=0&&col>=0&&col!=rawDrops[t],others++;mapput(otherexponents,col,v/2));
  if(v!=0&&col<0,out++);
 );
 if(vsel!=mapget(TV[t],selectorkey),error("selector_valuation_collection",t,vsel));
 if(out==0&&others==0,
   purecount++;
   if(vsel==2,squarecount++;link="J_equals_actual_source_selector_ideal",link="square_with_only_non_unit_power_of_source_selector"));
 if(out!=0||others!=0,link="principal_square_identified_J_has_raw_or_outside_residual_selector_class_NOT_identified");
 write(Str(replayout,"outside-and-other.tsv"),Str(t-1," other_raw_columns=",Vec(otherexponents)," out_nonzero_branch_count=",out," source_selector=",selectorkey));
 write(Str(replayout,"half-all-prime-exponents.gp"),Str(t-1," ",mapget(TV[t],selectorkey)," ",#Vec(TV[t])));
 /* This relation is always just the two-torsion/principal square consequence.
  * The raw mod-4 equation itself does NOT identify ClassGroup.mk(J) with the
  * selector class in the presence of other/outside prime factors. */
 write(Str(replayout,"replay-summary.tsv"),Str(t-1," ",rawDrops[t]," ",sp," ",selectorkey," ",vsel," ",others," ",out," ",link," full_NF_norm_and_literal_NNdn_balance=1 no_BNF=1 half_is_finite_exact_maximal_ideal_exponent_product=1 principalPi_zero_via_spanSingleton=1 no_class_number_claim=1 selector_class_equality_requires_zero_residual_or_separate_class_identity"));
 print("REPLAY_SELECTOR t=",t," raw=",rawDrops[t]," selector_valuation=",vsel," other_raw=",others," outside_f_GE2=",out," link=",link);
);
print("EXACT_SOURCE_SELECTOR_IDEALS_WITHOUT_RESIDUALS ",purecount," EXACT_SELECTOR_SQUARED_PARTS ",squarecount);
print("WEIGHTED_TABLE_REPLAY_COMPLETE exported_aggregate_rows=",#A," half_rows=",#HalfRows," literal_raw_rows_reconciled=",#V," raw_norms_and_NF_literal_norms_checked_for_all_20");
print("Sparse finite prime-exponent products explicitly describe the half fractional ideals; no dense HNF product or class-number algorithm was used; class identities with residual factors remain OPEN.");

};
replay_main();
quit;
