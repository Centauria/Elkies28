"""Emit flat literal GP statements, avoiding ambiguous nested-loop syntax."""
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
old = HERE / "attempt.gp"
if old.exists():
    shutil.copyfile(old, HERE / "rejected-nested-loop.gp")
source = ROOT / "research/elkies28-rank/generation/short-class-residual-factor/residual-factor.gp"
prefix = "\n".join(source.read_text(encoding="utf8").splitlines()[:19])
cases = [
    (20650099, 3215712),
    (315574902691581877528345013999136728634663121,
     1742622396584901136396536192672733868182527),
    (376018840263193489397987439236873583997122096511452343225772113000611087671413,
     27189037545566384582859951550337650846254588316306419786777928987480344383074),
]
blocks = [prefix]
for i, (p, r) in enumerate(cases):
    blocks.append(f"""
p{i}= {p};
r{i}= {r};
if(!isprime(p{i}),failcheck("literal rational prime rejected"));
if(subst(h,x,r{i})%p{i}!=0,failcheck("literal modular root rejected"));
W{i}=idealhnf(nf,p{i},x-r{i});
if(idealnorm(nf,W{i})!=p{i},failcheck("literal prime ideal norm rejected"));
R{i}=idealred(nf,[W{i},1]);
J{i}=R{i}[1]; alpha{i}=R{i}[2];
if(idealmul(nf,J{i},alpha{i})!=W{i},failcheck("literal reduction identity rejected"));
F{i}=idealfactor(nf,J{i},1202630);
complete{i}=(idealfactorback(nf,F{i})==J{i});
print("LITERAL_RAMIFIED_INDEX={i};p=",p{i},";r=",r{i});
print("RAMIFIED_PRIME_HNF=",idealhnf(nf,W{i}));
print("REDUCED_HNF=",idealhnf(nf,J{i}));
print("PRINCIPAL_MULTIPLIER=",alpha{i});
print("FINITE_FACTORIZATION=",F{i});
print("FACTORBACK_COMPLETE=",complete{i});
structure{i}=1;withinLimit{i}=1;
for(jj=1,matsize(F{i})[1],{{
  pp0=F{i}[jj,1].p; ff0=F{i}[jj,1].f; ee0=F{i}[jj,2]; nn0=idealnorm(nf,F{i}[jj,1]);
  if(type(ee0)!="t_INT" || ee0<=0 || !isprime(pp0) || nn0!=pp0^ff0,structure{i}=0);
  if(ff0!=1 || nn0!=pp0 || pp0>1202629,withinLimit{i}=0);
  print("FACTOR_DATA: p="pp0";f="ff0";norm="nn0";exponent="ee0)
}});
if(complete{i} && !structure{i},failcheck("completed factor structure rejected"));
print("DEGREE_ONE_WITHIN_RETAINED_CUTOFF=",withinLimit{i});
print("RAMIFIED_OUTCOME index={i};complete=",complete{i});
""")
blocks.append('print("THREE_LITERAL_RAMIFIED_REDUCTIONS_FINISHED; no generation conclusion");\nquit(23);\n')
output = "\n".join(blocks)
assert "bnfinit" not in output and "bnfc" not in output
assert output.count("=idealred(") == 3
assert output.count("if(idealmul(nf,J") == 3
(HERE / "attempt.gp").write_text(output, encoding="utf8")
print("FLAT_SOURCE_BYTES", len(output.encode("utf8")))
