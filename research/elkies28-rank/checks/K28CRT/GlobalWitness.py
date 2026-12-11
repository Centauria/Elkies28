#!/usr/bin/env python3
"""Fresh read-only verifier for the exact primitive row relation.

No determinant receipt or class-number result is used.  Passing absolute native
paths is recommended; the optional prefix only resolves historical paths read
through a filesystem mirror and never invokes WSL.
It is deliberately independent of the C++ verifier and production projector.
"""
import argparse, lzma, math, re
from pathlib import Path

# Version identity is supplied by Git.  This verifier checks the exact
# arithmetic identities, rather than accepting a file name or its digest.

def local_file(value):
    path = Path(value).resolve(strict=True)
    if not path.is_file():
        raise ValueError('not a regular local input file')
    return path

def words(handle, binary=False):
    for line in handle:
        if binary: line = line.decode('ascii')
        for word in line.split(): yield word
def checked_words(handle, binary, radix):
    word_re = r'-?[0-9a-f]+' if radix == 16 else r'-?[0-9]+'
    for word in words(handle, binary):
        if not re.fullmatch(word_re, word): raise ValueError('bad numeric token '+word)
        yield word


class NumericReader:
    def __init__(self, handle, binary=False, radix=10):
        self.it = checked_words(handle, binary, radix)
        self.radix = radix
    def next(self): return next(self.it)
    def integer(self): return int(self.next(), self.radix)
    def end(self, name):
        try: extra = next(self.it)
        except StopIteration: return
        raise ValueError('trailing ' + name + ': ' + extra)

class Reader:
    def __init__(self, handle): self.it = words(handle)
    def next(self): return next(self.it)
    def integer(self):
        s = self.next()
        if not re.fullmatch('-?[0-9]+', s): raise ValueError('bad decimal token')
        return int(s)
    def end(self, name):
        try: extra = next(self.it)
        except StopIteration: return
        raise ValueError('trailing ' + name + ': ' + extra)


def verify_relation(a_path, rows_path, ops_path, cert_path, excluded_row):
    """Check the exact primitive identity, then return `(d, signed row weights)`."""
    if not 0 <= excluded_row < 149155:
        raise ValueError('excluded row out of range')
    with rows_path.open('r', encoding='ascii') as f:
        header = [f.readline().strip()]
        if header != ['K28ROWS1 149155 92638 92638']: raise ValueError('wrong selected minor header')
        selected = []
        for line in f: selected.append(int(line))
    if len(selected) != 92638 or any(b <= a for a,b in zip([-1]+selected, selected)) or selected[-1] >= 149155:
        raise ValueError('B rows not strictly increasing and in range')
    chosen, pos = set(selected), {r:i for i,r in enumerate(selected)}
    seen = [False]*92638
    pivot = [False]*149155
    adds, seeds = [], 0
    def op_reader(f):
        for line in f:
            if isinstance(line, bytes): line = line.decode('ascii')
            for t in line.split(): yield t
    with ops_path.open('rb') as handle:
        op = op_reader(lzma.LZMAFile(handle) if ops_path.suffix == '.xz' else handle)
        if [next(op),next(op),next(op)] != ['K28INACTOPS1','149155','92638']:
            raise ValueError('wrong global-tape dimensions')
        for tag in op:
            if tag == '+':
                d,s,k = map(int,(next(op),next(op),next(op)))
                if not (0 <= d < 149155 and 0 <= s < 149155 and
                        d != s and s in chosen and not pivot[d] and not pivot[s] and k):
                    raise ValueError('invalid global add')
                adds.append((d,s,k))
            elif tag == 'p':
                r,c = int(next(op)),int(next(op))
                if not (r in chosen and 0 <= c < 92638 and not pivot[r] and not seen[c]): raise ValueError('invalid global p')
                pivot[r],seen[c] = True,True
            elif tag == 's':
                c = int(next(op))
                if not (0 <= c < 92638 and not seen[c]): raise ValueError('invalid global s')
                seen[c] = True;seeds += 1
            else: raise ValueError('unknown global op '+tag)
        if sum(seen) != 92638 or sum(pivot)+seeds != 92638: raise ValueError('incomplete global tape')
    with cert_path.open('r', encoding='ascii') as f:
        cert = f.read().split()
    if (cert[:5] != ['K28ROWORDER2','149155','92638',str(excluded_row),'9954'] or
            excluded_row in chosen or seeds != 9954):
        raise ValueError('wrong primitive witness header')
    vals = [int(t,16) for t in cert[5:]]
    d = vals[0]
    residual = [i for i in selected if not pivot[i]]
    if d <= 0 or len(vals) != 1+len(residual) or len(residual) != 9954: raise ValueError('wrong compact witness width')
    w = [0]*149155
    w[excluded_row] = -d
    for i,v in zip(residual, vals[1:]):w[i] = v
    for dest,src,k in reversed(adds): w[src] -= k*w[dest]
    if w[excluded_row] != -d: raise ValueError('excluded coefficient changed')
    g = 0
    for i,v in enumerate(w):
        if v and i != excluded_row and i not in chosen:
            raise ValueError(f'second excluded row used: {i}')
        if v: g = math.gcd(g,abs(v))
    if g != 1: raise ValueError('nonprimitive relation')
    # Accumulate directly by column. Holding every weighted entry separately
    # would retain millions of large integers until the end of the scan.
    sums = [0]*92638
    raw_columns = [False]*92638
    with a_path.open('r', encoding='ascii') as f:
        tokens = Reader(f)
        if [tokens.integer(),tokens.integer()] != [149155,92638]: raise ValueError('wrong signed matrix')
        for row in range(149155):
            width = tokens.integer()
            if not (0 <= width <= 92638): raise ValueError('bad raw width')
            weight = w[row]
            previous = -1
            for _ in range(width):
                col,val = tokens.integer(),tokens.integer()
                if not (previous < col < 92638 and val): raise ValueError('unsorted/bad A entry')
                raw_columns[col] = True; previous = col
                if weight: sums[col] += weight*val
        tokens.end('A')
    if not all(raw_columns): raise ValueError('raw input does not cover every column')
    for col, total in enumerate(sums):
        if total: raise ValueError(f'relation not zero at original column {col}')
    return d, w


def verify(a_path, rows_path, ops_path, cert_path, excluded_row=4):
    """Replay a primitive row identity; the default verifies the index witness."""
    d, _ = verify_relation(a_path, rows_path, ops_path, cert_path, excluded_row)
    print(f'PYTHON_EXACT_GLOBAL_ROW{excluded_row}_RELATION original_columns=92638 excluded_rows=1 primitive=1')
    print(f'RELATION -d * A[{excluded_row}] + integer_combination(B rows) = 0')
    print('This verifies the primitive relation, not nonsingularity or saturation of the selected minor.')
    print('CRT_COMPLETE=not_calculated_here; CLASS_NUMBER=not_calculated_here')
    return d

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verify',action='store_true',help='read existing four input files; do not write/copy/unlink anything')
    p.add_argument('--rows',type=Path,help='selected row certificate (with --verify)')
    p.add_argument('--ops',type=Path,help='full original inactivation tape, possibly .xz (with --verify)')
    p.add_argument('--cert',type=Path,help='exact original row-relation certificate (with --verify)')
    p.add_argument('--matrix',type=Path,help='explicit verified source.sparse; no implicit ambient path')
    p.add_argument('--excluded-row',type=int,default=4,help='specified omitted row, zero-based')
    # All inputs and outputs are local paths; no filesystem protocol adapter is used.
    a=p.parse_args()
    if a.verify:
        if not all((a.matrix,a.rows,a.ops,a.cert)):
            p.error('--verify needs explicit --matrix --rows --ops --cert')
        verify(local_file(a.matrix), local_file(a.rows), local_file(a.ops), local_file(a.cert),
               a.excluded_row)
        print('READ_ONLY_LOCAL_VERIFIER=True')
        return
    p.error('only the read-only --verify action is supported')

if __name__=='__main__':main()
