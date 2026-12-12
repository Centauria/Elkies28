/* Fresh candidate production from the literal K28 primary rows.
   No candidate/aggregate/half input is read.  All paths and the optional bounded
   smoke limit are instantiated by replay.py from command-line arguments.
   The complete mode recomputes all 73924 used rows, rather than replaying a
   previously emitted table.  The literal W over the 149155-row raw namespace is
   an explicit bounded input; this component does not regenerate W or raw CSR. */
default(breakloop,0);default(nbthreads,1);default(parisize,512000000);
default(parisizemax,1200000000);default(factor_proven,1);
if(version()!=[2,18,1],error("native_PARI_GP_2_18_1_required",version()));
H=x^3-35676022072134269484503481261046298223875964999429256003*x-81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
F=64023127168000*x^3+10309553525987840512490787747*x^2-3858878002265332645698861066081585182608*x-69043295714402138353376748510210837676894689434302674;
C1=64023127168000;C1P=Vec(factor(C1)[,1]);
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184;
P=[2,17,19,48463,20650099,376018840263193489397987439236873583997122096511452343225772113000611087671413,315574902691581877528345013999136728634663121];
K=nfinit([H,P]);
if(K.disc!=D || K.index!=C1 || K.sign!=[3,0],error("nf_literal"));
if(nfcertify(K)!=[],error("nf_certify"));
iso=nfisisom(F,H)[1];
kRaw=3436517841995946837496929249;
if(iso!=-(x+kRaw)/C1,error("raw_isomorphism_no_extra_dn"));
if(Mod(subst(F,x,iso),H)!=0,error("raw_isomorphism_root"));
eta5=(x^2+x-2)/125;T=11892007357378089828167827087015432741291999003664280001;
etaX=(x^2-kRaw*x-2*T)/C1;
qB=-716769199257024818225650967991032195887590641450968268435481292171614262123762699;
qC=614649976825565933708049955958278526362621584238520490726291661485598276563628646397559416973410799816935462660533107361;
if(Mod(etaX,H)^3+Mod(etaX,H)^2+qB*Mod(etaX,H)+qC!=0,error("etaX_exact_cubic"));
delta=(x^2+28726466206751*x+16167499087998)/C1;
deltaB=-1114472961575854947295269276311470353946082;
deltaA=310512495520912546005841277893131876111513812669920995845843572691359596740191106346;
deltaC=-25456394134274919537573492454230228076376500486824924312982520162986041456394418592780004607944612123051664380783411984561140;
if(Mod(delta,H)^3+deltaB*Mod(delta,H)^2+deltaA*Mod(delta,H)+deltaC!=0,error("delta_exact_cubic"));
base="@@PREPARED_DIR@@/";
tablebase="@@TABLE_DIR@@/";
outputbase="@@OUTPUT_DIR@@/";
RequestedRows=@@ROW_LIMIT@@;
ProgressEvery=@@PROGRESS_EVERY@@;
LiteralNamespaceRows=149155;
LiteralNamespaceColumns=92945;
V=readvec(Str(base,"rows.gp"));C=readvec(Str(base,"rowcsrs.gp"));
R=readvec(Str(base,"roots.gp"));S=readvec(Str(base,"specials.gp"));
if(#V!=#C || #V!=73924 || #R!=92928 || #S!=17,error("literal_input_shapes",#V,#C,#R,#S));
RowsToProcess=#V;
if(RequestedRows!=0,RowsToProcess=RequestedRows);
if(RowsToProcess<1 || RowsToProcess>#V,error("row_limit",RowsToProcess,#V));
if(ProgressEvery<1,error("progress_interval"));
IsFull=(RowsToProcess==#V);
ByPrime=Map();BySpecial=Map();LeafByColumn=Map();
loadlabels()={
 my(ll,d,p,expected_raw,anylabels,pk,oldp,n,pi);
 for(n=1,#R,d=R[n];p=d[2];
  if(n<=4884,expected_raw=n+14,expected_raw=n+16);
  if(type(d)!="t_VEC" || #d!=4 || d[1]!=expected_raw || d[1]<0 || d[1]>=LiteralNamespaceColumns || d[3]<0 || d[3]>=p,error("source_row_alignment",n,d));
  if(mapisdefined(LeafByColumn,d[1]),error("duplicate_source_leaf",d[1]));
  if(Mod(subst(H,x,d[4]),p)!=0,error("literal_translated_root_mod_p",d));
  if((-(C1*d[3]+kRaw)-d[4])%p!=0,error("raw_translated_model_change",d));
  mapput(LeafByColumn,d[1],p);
  if(!mapisdefined(ByPrime,p),mapput(ByPrime,p,List()));
  ll=mapget(ByPrime,p);listput(ll,[d[1],d[3],d[4]]);mapput(ByPrime,p,ll);
 );
 for(n=1,#S,d=S[n];p=d[2];
  if(type(d)!="t_VEC" || #d!=4 || d[1]<0 || d[1]>=LiteralNamespaceColumns,error("special_shape",d));
  if(mapisdefined(LeafByColumn,d[1],&oldp),if(oldp!=p,error("special_prime_disagreement",d[1],oldp,p)),mapput(LeafByColumn,d[1],p));
  if(!mapisdefined(BySpecial,p),mapput(BySpecial,p,List()));
  ll=mapget(BySpecial,p);listput(ll,d);mapput(BySpecial,p,ll);
 );
 if(#BySpecial!=9 || #Vec(mapget(BySpecial,2))!=2 || #Vec(mapget(BySpecial,3))!=3 || #Vec(mapget(BySpecial,5))!=3 || #Vec(mapget(BySpecial,17))!=2 || #Vec(mapget(BySpecial,19))!=2 || #Vec(mapget(BySpecial,48463))!=2,error("special_label_counts"));
 anylabels=0;pk=Vec(ByPrime);for(pi=1,#pk,p=pk[pi];anylabels+=#Vec(mapget(ByPrime,p)));
 if(anylabels!=#R || #LeafByColumn!=#R+#S,error("ordinary_or_special_leaf_namespace",anylabels,#LeafByColumn));
};
loadlabels();
sourcegen(e)={
 my(raw,kind,r);raw=e[1];kind=e[2];r=e[3];
 if(kind=="theta",return(x+r));
 if(kind=="beta",return(x-r));
 if(kind=="eta5",return(eta5+r));
 if(kind=="etaX",return(etaX+r));
 if(kind=="delta",return(delta+r));
 error("unknown_source_kind",kind,r);
};
PC=Map();bankvi=0;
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
      listput(candidates,["Datum_theta_root",d[1],d[2],nfeltval(K,g,q)]);
     );
    );
   );
   if(mapisdefined(BySpecial,p),ss=Vec(mapget(BySpecial,p));
    for(j=1,#ss,d=ss[j];e=[d[1],d[3],d[4]];g=sourcegen(e);
     if(nfeltval(K,g,q)>0,listput(candidates,[d[3],d[1],d[4],nfeltval(K,g,q)]));
    );
   );
   if(#candidates!=1,error("source_branch_leaf_cardinality",p,k,Vec(candidates),q));
   d=candidates[1];matched=d[2];
   if(!mapisdefined(LeafByColumn,matched,&vv) || vv!=p,error("leaf_prime_namespace",matched,p,vv));
   if(bankvi<3,
    print("ROOT_SOURCE_MEMBER raw=",matched," p=",p," GPindex=",k,
          " type=",d[1]," root_or_eta0=",d[3]," genval=",d[4]," e/f=",q.e,"/",q.f," qgen=",q.gen);bankvi++;
   );
  );
  if(q.f>=2 && matched!=-1,error("other_degree_leaf_must_be_unlisted",p,k));
  B[k]=[q,matched,p,k];
 );
 mapput(PC,p,B);return(B);
};
/* Scalar in-place updates of directly stored fresh 20-vectors, exactly as in
   the optimized literal replay.  A large Map is never passed as an argument,
   nor extracted/reassigned as a large global component on every update.
   BranchKeys records a computed nonzero principal valuation even when the
   eventual twenty-component aggregate cancels to zero (in particular f=2). */
G=Map();BranchKeys=Map();AllNPBranches=Map();Seen=Map();lastms=gettime();
accumbranch(p,k,t,wi,v)={
 my(key,ev);key=p*4+k;
 if(k<1||k>3||key%4!=k,error("accumbranch_one_based_key",p,k,key));
 mapput(BranchKeys,key,1);
 if(mapisdefined(G,key,&ev),if(#ev!=20,error("computed_width")),ev=vector(20));
 ev[t]+=wi*v;mapput(G,key,ev);
};
run_literal()={
 my(ii,d,expected,z,ws,np,pp,B,q,v,w,Q,A,e,p,k,normv,sumv,pn,actualnorm,er,j,vv,ip,AKeys);
 for(ii=1,RowsToProcess,
  d=V[ii];expected=C[ii];
  if(type(d)!="t_VEC" || #d!=25 || type(expected)!="t_VEC" || #expected!=2 || d[1]!=expected[1] || d[1]<0 || d[1]>=LiteralNamespaceRows,error("row_alignment_or_149155_namespace",ii));
  if(ii>1 && d[1]<=V[ii-1][1],error("ordered_literal_rows",ii));
  z=d[2]+d[3]*iso;if(z==0,error("zero_input",d[1]));
  actualnorm=nfeltnorm(K,z);
  if(actualnorm!=d[4]/d[5],error("literal_full_NF_norm",d[1]));
  ws=vector(20,t,d[t+5]);
  for(t=1,20,if(type(ws[t])!="t_INT" || ws[t]<0 || ws[t]>3,error("literal_weight_type",ii,t,ws[t])));
  Q=idealhnf(K,1);A=Map();
  np=Set(concat(Vec(factor(abs(d[4]))[,1]),C1P));
  for(ip=1,#np,p=np[ip];B=getbranches(p);sumv=0;
   for(k=1,#B,q=B[k][1];mapput(AllNPBranches,p*4+k,1);v=nfeltval(K,z,q);
    if(denominator(v)!=1,error("fractional_principal_exponent",d[1],p,k,v));
    sumv+=q.f*v;
    if(v!=0,
     Q=idealmul(K,Q,idealpow(K,q,v));
     for(t=1,20,w=ws[t];if(w!=0,accumbranch(p,k,t,w,v)));
     if(B[k][2]>=0,mapput(A,B[k][2],v));
    );
   );
   /* Every f=2 and f=3 valuation contributes to this norm cover. */
   pn=valuation(actualnorm,p);
   if(sumv!=pn,error("all_NP_branch_norm_cover",d[1],p,sumv,pn));
  );
  er=expected[2];
  for(j=1,#er,e=er[j];
   if(type(e)!="t_VEC" || #e!=2 || e[1]<0 || e[1]>=LiteralNamespaceColumns || e[2]==0,error("raw_CSR_entry",ii,e));
   if(!mapisdefined(A,e[1],&vv) || vv!=e[2],error("raw_CSR_valuation",d[1],e,A));
  );
  if(#A!=#er,error("unlisted_or_duplicate_raw_column",d[1],A,er));
  AKeys=Vec(A);for(j=1,#AKeys,mapput(Seen,AKeys[j],1));
  if(idealhnf(K,nfalgtobasis(K,z))!=Q,error("complete_principal_HNF",d[1]));
  if(ii%ProgressEvery==0,
   write(Str(outputbase,"checkpoint.txt"),Str("literal_rows_completed=",ii," last_actual_row=",d[1]," computed_branch_keys=",#BranchKeys," all_NP_physical_branches=",#AllNPBranches," raw_columns_seen=",#Seen));
   print("LITERAL_CHECKPOINT ",ii," last_actual_row=",d[1]," computed_branch_keys=",#BranchKeys," all_NP_physical_branches=",#AllNPBranches," rawcols_seen=",#Seen," live_ms=",gettime()," delta_ms=",gettime()-lastms);lastms=gettime();
  );
 );
};
print("CHECKPOINT 0 literal_rows_completed=0 literal_namespace_rows=",LiteralNamespaceRows," requested_rows=",RowsToProcess);
run_literal();
write(Str(outputbase,"checkpoint.txt"),Str("literal_rows_completed=",RowsToProcess," last_actual_row=",V[RowsToProcess][1]," computed_branch_keys=",#BranchKeys," all_NP_physical_branches=",#AllNPBranches," raw_columns_seen=",#Seen));
if(#AllNPBranches<#BranchKeys,error("computed_branch_not_in_NP_decomposition",#AllNPBranches,#BranchKeys));
if(IsFull && #BranchKeys!=73927,error("actual_full_branch_count_not_73927",#BranchKeys));
/* G above is the only full map, built directly from literal valuations.
   No T/source candidate table exists in this producer. */
export_candidates()={
keys=vecsort(Vec(G));
if(Vec(BranchKeys)!=keys,error("fresh_full_and_nonzero_principal_key_union"));
HalfPossible=1;Half=Map();DegreeOne=0;OtherDegree=0;ZeroVectors=0;UsedLeaves=Map();
write(Str(outputbase,"branch-summary.tsv"),"# rationalPrime oneBasedGPindex rawColumnOrMinusOne residueDegree keyIsP4PlusK fullVectorIsZero computedFromLiteral");
for(i=1,#keys,key=keys[i];p=floor(key/4);k=key%4;
 if(p*4+k!=key || k<1 || k>3,error("namespace_decode",key));
 B=getbranches(p);if(k>#B,error("GP_branch_index_bounds",p,k,#B));
 q=B[k][1];col=B[k][2];vals=mapget(G,key);ZeroVector=1;
 if(q.f==1,DegreeOne++;if(col<0,error("degree_one_without_leaf",key)),OtherDegree++;if(col!=-1,error("other_degree_raw_namespace",key,col)));
 if(col>=0,
  if(!mapisdefined(LeafByColumn,col,&leafPrime) || leafPrime!=p,error("candidate_leaf_namespace",key,col,leafPrime));
  mapput(UsedLeaves,col,p);
 );
 for(t=1,20,
  if(type(vals[t])!="t_INT",error("nonintegral_full_output",key,t,vals[t]));
  if(vals[t]!=0,ZeroVector=0);
  if(IsFull && vals[t]%2!=0,error("odd_complete_weighted_valuation",key,t,vals[t]));
  if(vals[t]%2!=0,HalfPossible=0);
 );
 if(ZeroVector,ZeroVectors++);
 if(HalfPossible,mapput(Half,key,vector(20,t,vals[t]/2)));
 write(Str(outputbase,"branch-summary.tsv"),Str(p," ",k," ",col," ",q.f," ",p*4+k==key," ",ZeroVector," literal_main_weighted_valuation=1"));
);
if(IsFull && !HalfPossible,error("internal_full_half_gate"));
if(IsFull && #Half!=#G,error("full_half_namespace_incomplete",#G,#Half));
if(IsFull && (#V!=73924 || RowsToProcess!=73924),error("full_literal_loop_incomplete",RowsToProcess,#V));
/* Distinguish the candidate key union from every accessed NP decomposition
   branch. A branch in AllNPBranches but not G was actually visited and had v=0
   on EVERY selected literal row: a nonzero v unconditionally creates a G key.
   Emit those computed zeros instead of silently treating idealprimedec coverage
   as a nonzero candidate. They are not extra artificial candidate-table rows. */
PhysicalNPByDegree=vector(3);ZeroOnlyNPByDegree=vector(3);PhysicalOtherZero=0;
write(Str(outputbase,"computed-zero-NP-branches.tsv"),"# rationalPrime oneBasedGPindex rawColumnOrMinusOne residueDegree all_selected_literal_principal_valuations_zero full_weighted_vector_zero_by_completed_G_derivation");
allNPkeys=vecsort(Vec(AllNPBranches));
for(i=1,#allNPkeys,key=allNPkeys[i];p=floor(key/4);k=key%4;B=getbranches(p);q=B[k][1];
 if(q.f<1||q.f>3,error("unknown_NP_residue_degree",key,q.f));PhysicalNPByDegree[q.f]++;
 if(!mapisdefined(G,key),
  PhysicalOtherZero++;ZeroOnlyNPByDegree[q.f]++;
  if((q.f==1&&B[k][2]<0)||(q.f>=2&&B[k][2]!=-1),error("zero_only_source_degree_or_namespace",key,q.f,B[k][2]));
  write(Str(outputbase,"computed-zero-NP-branches.tsv"),Str(p," ",k," ",B[k][2]," ",q.f," 1 1"));
 );
);
if(PhysicalOtherZero!=#AllNPBranches-#G,error("physical_zero_branch_accounting",PhysicalOtherZero,#AllNPBranches,#G));
/* Output is emitted only after the selected literal loop and every derived
   vector check above.  A failed computation leaves no successful table. */
for(i=1,#keys,key=keys[i];p=floor(key/4);k=key%4;B=getbranches(p);
 write(Str(tablebase,"aggregate.gp"),Str([p,k,B[k][2],mapget(G,key)]));
);
if(HalfPossible,
 for(i=1,#keys,key=keys[i];p=floor(key/4);k=key%4;B=getbranches(p);full=mapget(G,key);half=mapget(Half,key);
  for(t=1,20,if(type(half[t])!="t_INT" || full[t]!=2*half[t],error("full_not_twice_half",key,t,full[t],half[t])));
  write(Str(tablebase,"half.gp"),Str([p,k,B[k][2],half]));
 );
);
write(Str(outputbase,"production-summary.tsv"),"# field value");
write(Str(outputbase,"production-summary.tsv"),Str("literal_rows_completed ",RowsToProcess));
write(Str(outputbase,"production-summary.tsv"),Str("literal_raw_namespace_rows ",LiteralNamespaceRows));
write(Str(outputbase,"production-summary.tsv"),Str("computed_branches ",#G));
write(Str(outputbase,"production-summary.tsv"),Str("NP_degree1_branches ",DegreeOne));
write(Str(outputbase,"production-summary.tsv"),Str("NP_other_degree_branches ",OtherDegree));
write(Str(outputbase,"production-summary.tsv"),Str("all_accessed_physical_NP_branches ",#AllNPBranches));
write(Str(outputbase,"production-summary.tsv"),Str("all_accessed_physical_NP_residue_degrees ",PhysicalNPByDegree));
write(Str(outputbase,"production-summary.tsv"),Str("computed_physical_only_zero_NP_branches ",PhysicalOtherZero));
write(Str(outputbase,"production-summary.tsv"),Str("computed_physical_only_zero_NP_residue_degrees ",ZeroOnlyNPByDegree));
write(Str(outputbase,"production-summary.tsv"),Str("degree_one_leaf_cardinality_exactly_one ",DegreeOne));
write(Str(outputbase,"production-summary.tsv"),Str("source_leaf_namespace Cardinality=",#LeafByColumn," UsedCandidateLeaves=",#UsedLeaves," OrdinaryRoots=",#R," Specials=",#S," rawColumnOrMinusOne=[-1,92944] p4k_unique=1"));
write(Str(outputbase,"production-summary.tsv"),Str("computed_zero_full_vectors ",ZeroVectors));
write(Str(outputbase,"production-summary.tsv"),Str("full_equals_twice_half ",HalfPossible));
write(Str(outputbase,"production-summary.tsv"),Str("principal_HNF_NF_norm_raw_CSR_every_selected_row 1"));
if(IsFull,
 if(#G!=73927 || DegreeOne+OtherDegree!=#G,error("final_branch_shape",#G,DegreeOne,OtherDegree));
 print("CANDIDATE_FROM_LITERAL_PRIMARY_ROWS_COMPLETE literal_rows=",RowsToProcess," branches=",#G," raw_namespace_rows=",LiteralNamespaceRows," full_HNF_NF_norm_raw_CSR=1 full_equals_twice_half=1");
 print("CANDIDATE_NP_BRANCH_COUNTS degree1=",DegreeOne," other_degree=",OtherDegree," total=",DegreeOne+OtherDegree," physical_NP=",#AllNPBranches," physical_residue_degrees=",PhysicalNPByDegree);
 print("CANDIDATE_LEAF_NAMESPACE_CONSISTENT source_leaves=",#LeafByColumn," used_candidate_leaves=",#UsedLeaves," ordinary_roots=",#R," specials=",#S," degree1_leaf_cardinality=1 rawColumnOrMinusOne=OK p4k=OK");
 print("CANDIDATE_ZERO_VECTORS_FROM_COMPUTED_CANCELLATION count=",ZeroVectors," candidate_f2_not_preomitted=1");
 print("COMPUTED_PHYSICAL_ONLY_ZERO_NP_BRANCHES count=",PhysicalOtherZero," residue_degrees=",ZeroOnlyNPByDegree," output=computed-zero-NP-branches.tsv branch_valuations_not_preomitted=1");
,
 print("LITERAL_SUBSET_SCHEMA_SMOKE_COMPLETE rows=",RowsToProcess," branches=",#G," full_HNF_NF_norm_raw_CSR=1 all_full_even=",HalfPossible," half_emitted=",HalfPossible," NOT_A_COMPLETE_CANDIDATE_SET=1");
 print("SMOKE_NP_BRANCH_COUNTS degree1=",DegreeOne," other_degree=",OtherDegree," total=",DegreeOne+OtherDegree);
);
};
export_candidates();
quit;
