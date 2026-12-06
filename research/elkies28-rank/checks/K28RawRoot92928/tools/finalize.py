#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re,subprocess,sys
HERE=Path(__file__).resolve().parents[1]
OUT=HERE/'verification/full'
mods=(HERE/'modules.txt').read_text().splitlines()
assert len(mods)==377 and len(set(mods))==377
status={}
for line in (OUT/'status.tsv').read_text().splitlines():
    ts,m,rc,secs=line.split('\t')
    assert m not in status,('duplicate',m)
    status[m]=(ts,int(rc),int(secs))
assert set(status)==set(mods),(set(mods)-set(status),set(status)-set(mods))
assert all(rc==0 for _,rc,_ in status.values()),[(m,v) for m,v in status.items() if v[1]]
allowed={'propext','Classical.choice','Quot.sound'}
reports=[]
for m in mods:
    log=OUT/'logs'/(m+'.log')
    text=log.read_text()
    expected=9 if m=='K28CompactRoot' else (6 if m=='RawRootAll' else (7 if m=='RawRootAudit' else (1 if m.startswith('RawRoot.G') else 4)))
    found=[]
    for q in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
        ax=[] if q[3] is None else [x.strip() for x in q[3].split(',')]
        found.append({'module':m,'name':q[1],'axioms':ax})
    assert len(found)==expected,(m,len(found),expected)
    bad=[x for x in found if not set(x['axioms'])<=allowed]
    assert not bad,(m,bad)
    assert 'sorryAx' not in text and 'declaration uses `sorry`' not in text,m
    reports.extend(found)
artifacts=[]
for m in mods:
    p=OUT/'out'/Path(*m.split('.'))
    p=p.with_suffix('.olean')
    assert p.exists() and p.stat().st_size>0,p
    artifacts.append((p,hashlib.sha256(p.read_bytes()).hexdigest()))
assert len(list((OUT/'out').rglob('*.olean')))==len(mods)
(OUT/'axioms.json').write_text(json.dumps({'modules':len(mods),'reports':len(reports),'unexpected':[],'entries':reports},indent=2)+'\n')
(OUT/'artifacts.sha256').write_text(''.join(h+'  '+str(p.relative_to(OUT))+'\n' for p,h in artifacts))
summary={'result':'ALL_RAW_ROOT_MODULES_FRESH_AND_AXIOMS_OK','modules':len(mods),
 'blocks':363,'block_size':256,'raw_columns':92928,'groups':11,
 'source_columns_sha256':'e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb',
 'axiom_reports':len(reports),'allowed_axioms':sorted(allowed),
 'first_utc':min(x[0] for x in status.values()),'last_utc':max(x[0] for x in status.values()),
 'status_seconds_sum':sum(x[2] for x in status.values()),
 'scope':'92928 raw r-columns only; 17 special j-columns, retained empty deletion, generation and kernel exactness absent'}
(OUT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(OUT/'finished.txt').write_text('RESULT=ALL_RAW_ROOT_MODULES_FRESH_AND_AXIOMS_OK\nLAST_UTC='+summary['last_utc']+'\nREPORTS='+str(len(reports))+'\n')
print(json.dumps(summary,indent=2))
