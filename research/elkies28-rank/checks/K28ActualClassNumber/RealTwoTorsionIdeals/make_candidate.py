"""Generate the parameterized complete replay input from explicit bounded data.
This is NOT a whole-source producer: it starts with literal prepared rows and a
candidate aggregate/half table corpus. Native GP must then recompute all literal
principal valuations; this Python source only parses integers and fills paths.
"""
from __future__ import annotations
import argparse, ast, hashlib, json
from pathlib import Path
import sys

if sys.version_info[:2] != (3,12):
    raise RuntimeError('Standard CPython 3.12 is required')

HERE = Path(__file__).resolve().parent
INPUT_LAYERS = ('rows.gp','rowcsrs.gp','roots.gp','specials.gp')
EXPECTED_TEMPLATE = '2bc274b7396984ac9ad1412dcb5a54b5621e2a87a9ea18269fc9a6d25258cb9b'


def sha(path: Path) -> str:
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            h.update(block)
    return h.hexdigest()


def native_dir(path: Path) -> str:
    text=str(path.resolve()).replace('\\','/')
    if any(c in text for c in ('\n','\r','"')):
        raise ValueError('unsupported quote/newline in native path')
    return text+'/'


def immutable_preparation_info(prepared: Path) -> dict:
    names={name:sha(prepared/name) for name in INPUT_LAYERS}
    manifest=prepared/'preparation.json'
    source={'prepared_gpsha256':names,'manifest_present':manifest.is_file()}
    if manifest.is_file():
        info=json.loads(manifest.read_text(encoding='utf-8'))
        direct=info.get('input_sha256',{})
        if direct.get('weights')!='cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda':
            raise ValueError('preparation does not identify the literal verified W')
        if direct.get('csr')!='c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1':
            raise ValueError('preparation does not identify the literal verified CSR')
        if info.get('used_rows')!=73924:
            raise ValueError('prepared rows are not the entire used literal-W corpus')
        source['preparation_manifest_sha256']=sha(manifest)
        source['source_input_sha256']=direct
    return source


def parse_record(text: str, source: Path, index: int, convert_gp: bool) -> list:
    t=text.strip()
    if convert_gp:
        vals=ast.literal_eval(t)
    else:
        fields=t.split(None,3)
        if len(fields)!=4:
            raise ValueError((str(source),index,'expected three integers and a 20-vector'))
        vals=[*[int(x) for x in fields[:3]],ast.literal_eval(fields[3])]
    if type(vals) is not list or len(vals)!=4 or type(vals[3]) is not list or len(vals[3])!=20:
        raise ValueError((str(source),index,'shape must [p,index,rawColumn,20-vector]'))
    p,k,col=vals[:3]
    if any(type(v) is not int for v in vals[:3]+vals[3]):
        raise ValueError((str(source),index,'not exact integer input'))
    if p<=1 or not 1<=k<=3 or col< -1 or col>=92945:
        raise ValueError((str(source),index,'invalid branch or raw column'))
    return vals


def read_table(source: Path) -> dict[int,list]:
    gp=source.suffix=='.gp'
    with source.open(encoding='utf-8') as f:
        rows=f.readlines()
    if not gp and (not rows or not rows[0].startswith('#')):
        raise ValueError('TSV candidate table requires an explicit header')
    records=[parse_record(text,source,i,gp) for i,text in enumerate(rows,1) if text.strip()]
    if len(records)!=73927:
        raise ValueError((source,'complete bounded corpus requires exactly 73927 branches',len(records)))
    out={}
    for p,k,col,values in records:
        key=p*4+k
        if p*4+k!=key or key in out:
            raise ValueError((source,'duplicate key',key))
        out[key]=[p,k,col,values]
    return out


def formatted(record: list) -> str:
    return '['+','.join(map(str,record[:3]))+',['+','.join(map(str,record[3]))+']]\n'


def main() -> int:
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prepared', required=True, type=Path)
    ap.add_argument('--candidate-tables', required=True, type=Path)
    ap.add_argument('--output-dir', required=True, type=Path)
    ap.add_argument('--template',type=Path,default=HERE/'ReplaySquareIdeals.gp')
    ap.add_argument('--owned-prepare-dirs',nargs='+',type=str,help=argparse.SUPPRESS)
    args=ap.parse_args()
    prepared=args.prepared.resolve();tables=args.candidate_tables.resolve();out=args.output_dir.resolve()
    if out.exists():
        if not (out.is_dir() and args.owned_prepare_dirs):
            raise RuntimeError('fresh output directory required: '+str(out))
        children=list(out.iterdir())
        if {child.name for child in children}!=set(args.owned_prepare_dirs) or not all(child.is_dir() for child in children):
            raise RuntimeError('only the prepared directories created by the --from-raw orchestrator may pre-exist; unrelated output is forbidden')
    template_path=args.template.resolve()
    if sha(template_path)!=EXPECTED_TEMPLATE:
        raise ValueError('only the accepted full literal replay template is supported')
    source=template_path.read_text(encoding='utf-8')
    prereq=('nfcertify(K)!=[]','nfeltnorm(K,z)!=d[4]/d[5]',
            'idealhnf(K,nfalgtobasis(K,z))!=Q','Vec(G)!=Vec(T)',
            'REPLAY_LITERAL_COMPLETE_ROWS','idealprimedec(K,p)')
    for term in prereq:
        if term not in source:
            raise ValueError('the full literal replay invariant is missing: '+term)
    info=immutable_preparation_info(prepared)
    aggregate=read_table(tables/'aggregate.gp') if (tables/'aggregate.gp').is_file() else read_table(tables/'aggregate-valuations.tsv')
    halves=read_table(tables/'half.gp') if (tables/'half.gp').is_file() else read_table(tables/'half-fractional-exponents.tsv')
    if set(aggregate)!=set(halves):
        raise ValueError('full/half key sets disagree')
    for key,row in aggregate.items():
        h=halves[key]
        if row[:3]!=h[:3] or len(row[3])!=20 or len(h[3])!=20:
            raise ValueError(('full/half schema mismatch',key))
        for a,b in zip(row[3],h[3]):
            if a%2!=0 or a!=2*b:
                raise ValueError(('full/half nonintegral or mismatching exact half',key,a,b))
    table_dir=out/'candidate-tables'
    table_dir.mkdir(parents=True)
    for name,data in [('aggregate.gp',aggregate),('half.gp',halves)]:
        with (table_dir/name).open('w',encoding='ascii') as f:
            for key in sorted(data):
                f.write(formatted(data[key]))
    source=source.replace('@@PREPARED_DIR@@',native_dir(prepared))
    source=source.replace('@@TABLE_DIR@@',native_dir(table_dir))
    source=source.replace('@@OUTPUT_DIR@@',native_dir(out))
    if '@@' in source:
        raise ValueError('unfilled runtime parameter')
    script=out/'ReplaySquareIdeals.gp'
    script.write_text(source,encoding='utf-8')
    regenerated=sha(script)
    # The hash above is an artifact identifier, not a proof certificate.
    record={
        'status':'PREPARED_NOT_RUN',
        'mode':'bounded replay from explicit literal prepared rows and explicit candidate tables; not whole-source production',
        'prepared_dir':str(prepared),'candidate_table_source':str(tables),'out_dir':str(out),
        'input_artifact_identity':info,
        'full_branch_rows':len(aggregate),'half_branch_rows':len(halves),
        'full_and_half_vectors_are_exact_integers':True,
        'integer_schema_only__not_an_arithmetic_certificate':True,
        'template_sha256':sha(template_path),'replay_gp_sha256':regenerated,
        'native_command_future':['EXPLICIT_GP_2_18_1_PATH','-s','512000000','--default','parisizemax=1200000000',str(script)],
        'native_acceptance':'must independently replay all 73924 literal used rows and every branch/norm/CSR/HNF/full vector; then clean stderr and GP return code0',
        'selector_class_equality':'not inferred from J or raw mod4; ordinary selector reference is explicitly separate',
        'standard_python':sys.version
    }
    (out/'generation.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'script':str(script),'sha256':regenerated,'status':record['status'],'rows':len(aggregate)}))
    return 0

if __name__=='__main__':
    raise SystemExit(main())
