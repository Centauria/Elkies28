#!/usr/bin/env python3
"""Host-native independent audit of existing CRT receipts and row interaction.

This script never invokes WSL. It verifies all matching original/replay
records and their binding raw-input identities, then reconstructs |det(B)|/d.
This is an upper bound for the actual full-row quotient, not an unqualified
saturation assertion. No class-number assumption is used.
"""
import argparse, hashlib, json, math, pathlib, re

PINS = {'matrix': '64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45',
        'rows': '455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f',
        'ops': '08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d',
        'bound': '5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3'}
FIELDS = {'p', 'det', 'rank', 'n', 'raw_rank', 'factor', 'core_sha256',
          'file_sha256', 'factor_sha256', 'core_bytes', 'A_sha256', 'rows_sha256',
          'ops_sha256', 'source_sha256', 'detector_sha256', 'index', 'original_lane',
          'utc'}

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

def require(cond, what):
    if not cond: raise RuntimeError(what)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--campaign', required=True, type=pathlib.Path)
    ap.add_argument('--replay', type=pathlib.Path)
    ap.add_argument('--source-prefix', type=pathlib.Path,
                    default=pathlib.Path(r'\\wsl.localhost\Ubuntu'),
                    help='read-only mount of historical POSIX paths; never executes WSL')
    a = ap.parse_args()
    def source_path(value):
        path = pathlib.Path(value)
        if str(value).startswith('/'):
            require(a.source_prefix.is_absolute(), 'native mapping requires absolute UNC source prefix')
            return a.source_prefix / str(value).lstrip('/')
        return path
    root, replay = a.campaign, a.replay
    require(root.is_dir(), '--campaign is a read-only private input directory')
    if replay: require(replay.is_dir() and replay.resolve() != root.resolve(), 'separate frozen replay directory')
    cfg_bytes = (root / 'config.json').read_bytes()
    plan_bytes = (root / 'plan.json').read_bytes()
    cfg, plan = json.loads(cfg_bytes), json.loads(plan_bytes)
    csha = hashlib.sha256(cfg_bytes).hexdigest()
    canonical = lambda obj: (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode('ascii')
    require(cfg_bytes == canonical(cfg) and plan_bytes == canonical(plan), 'noncanonical plan')
    require((cfg['m'],cfg['n']) == (149155,92638) and cfg['version'] == 'K28CRT1', 'not the actual signed matrix campaign')
    require(plan['schema'] == 'K28CRTPLAN1' and plan['crt_config_sha256'] == csha, 'bad plan identity')
    for name,want in PINS.items():
        source = source_path(cfg['files'][name]['path'])
        require(source.is_absolute() and source.is_file(), 'unlocatable original source: '+name)
        require(cfg['files'][name]['sha256'] == want == sha(source), 'changed input '+name)
    certificate = None
    for witness in plan['witnesses']:
        path = source_path(witness['path'])
        require(sha(path) == witness['sha256'], 'bad witness binding')
        if path.suffix == '.cert': certificate = path
    require(certificate is not None, 'missing full-width primitive row interaction')
    with certificate.open('r', encoding='ascii') as f:
        require(f.readline().split() == ['K28ROWORDER2','149155','92638','4','9954'], 'wrong row identity')
        denominator = int(f.readline(), 16)
    require(sha(certificate) == '83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2' and denominator > 0, 'wrong pinned trustworthy row equation')
    with source_path(cfg['files']['bound']['path']).open('r',encoding='ascii') as f:
        bound_line=f.readline()
    require(re.fullmatch(r'index_bound [0-9a-f]+\n',bound_line) is not None,'noncanonical exact bound')
    bound = int(bound_line.split()[1],16); quotient_bound = bound // denominator
    require(int(plan['quotient_bound_hex'],16) == quotient_bound and denominator > 0, 'wrong numerator orientation')
    primes = [p for la in plan['lanes'] for p in la['primes']]
    require(primes == sorted(primes,reverse=True) and len(primes) == len(set(primes)) == 1381 == plan['primes'], 'bad plan')
    records={}
    for la in plan['lanes']:
        for p in la['primes']:
            require(2**19<p<2**20 and all(p%q for q in range(2,math.isqrt(p)+1)) and denominator%p, 'bad prime')
            path = root / la['dir'] / 'records' / f'{p:07d}.json'
            if not path.is_file(): continue
            expect = {'config_sha256': csha,'p':p}
            require(path.read_bytes()==canonical({**expect,'det_mod_p':json.loads(path.read_bytes())['det_mod_p']}), 'noncanonical old receipt')
            r=json.loads(path.read_bytes());require(r['config_sha256']==csha and r['p']==p and isinstance(r['det_mod_p'],int) and 0<=r['det_mod_p']<p,'bad original')
            records[p]=r['det_mod_p']
    if replay:
        for p in primes:
            path = replay/'records'/f'{p:07d}.log'
            if not path.is_file(): continue
            text=path.read_text('ascii')
            require(text.startswith('FLINT_REPLAY_V1\t') and text.endswith('\n') and text.count('\n')==1,'bad replay record')
            d=dict(field.split('=',1) for field in text[:-1].split('\t')[1:])
            require(set(d)==FIELDS,'bad independent schema')
            integer = lambda k: d[k].isdigit() and isinstance(int(d[k]),int)
            require(all(integer(k) for k in ['p','det','rank','n','raw_rank','factor','core_bytes','index','original_lane']),'noninteger')
            require(d['p']==str(p) and d['rank']==d['n']=='9954' and d['raw_rank']=='92638','wrong dimension')
            require(d['core_bytes']==str(396328488) and d['core_sha256']==d['file_sha256'],'unsupported core')
            for k in ['A_sha256','rows_sha256','ops_sha256']:
                require(re.fullmatch('[0-9a-f]{64}',d[k]) is not None,'bad hash')
            require((d['A_sha256'],d['rows_sha256'],d['ops_sha256'])==(PINS['matrix'],PINS['rows'],PINS['ops']),'forensic data mismatch')
            require(0<=int(d['det'])<p and int(d['factor']) in (1,p-1),'bad independent residue')
            require(p in records and records[p]==int(d['det']),'independent determinant mismatch '+str(p))
    print('PRIMARY_RECEIPTS',len(records),'INDEPENDENT_RECEIPTS',sum((replay/'records'/f'{p:07d}.log').is_file() for p in primes) if replay else 0)
    require(len(records)==1381,'incomplete primary: no reconstructed value claimed')
    if replay: require(all((replay/'records'/f'{p:07d}.log').is_file() for p in primes),'incomplete independent replay: no full cross-implementation claim')
    x,mod=0,1
    for p in primes:
        q = records[p]*pow(denominator,-1,p)%p
        require(denominator*q%p==records[p],'q/d orientation error')
        x += mod*((q-x)*pow(mod,-1,p)%p);mod *= p
        require(denominator*x%p==records[p],'local modular CRT mismatch')
    require(mod>2*quotient_bound and mod.bit_length()==plan['product_bits'],'insufficient exact CRT coverage')
    q=x-mod if 2*x>mod else x
    require(abs(q)<=quotient_bound,'selected quotient exceeds rigorously bounded face')
    require(denominator!=0,'not an equality to quotient volume')
    print('INDEPENDENT_CRT_RECONSTRUCTION modulus_bits='+str(mod.bit_length())+' bound_bits='+str(quotient_bound.bit_length()))
    print('SELECTED_QUOTIENT_Q='+str(q))
    print('SELECTED_QUOTIENT_HEX='+format(q,'x'))
    print('SELECTED_QUOTIENT_BIT_LENGTH='+str(abs(q).bit_length()))
    print('GCD_Q_DENOMINATOR='+str(math.gcd(abs(q),denominator)))
    print('SELECTED_INDEX_DIVISIBILITY: |det(B)| = exactly q*d, independently from row relation')
    print('BOUNDED_EXACT: det(B)=q*d; actual full-row index D_A divides |q|=|det(B)|/d')
    print('NO_SATURATION_EQUALS_CLAIM: distinguished row equality is not yet established by CRT')
    print('CLASS_NUMBER=NOT_CALCULATED no unit/regulator claim')

if __name__ == '__main__':main()
