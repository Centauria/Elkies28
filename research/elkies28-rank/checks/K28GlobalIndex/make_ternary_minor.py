#!/usr/bin/env python3
"""Take the verified dyadic minor hint, swap its two fixed rows, remap pivots."""
import sys


def main(previous_ids, original_pivots, new_ids, subset_pivots):
    with open(previous_ids, 'rb') as inp:
        if inp.readline().split() != [b'K28ROWS1', b'149155', b'92638', b'92638']:
            raise ValueError('wrong dyadic-minor shape')
        old = [int(line) for line in inp]
    if len(old) != 92638 or not 0 <= old[0] or old[-1] >= 149155 or any(a >= b for a, b in zip(old, old[1:])):
        raise ValueError('invalid dyadic-minor row list')
    if 134931 not in old or 4 in old:
        raise ValueError('unexpected row swap')
    rows = sorted((set(old) - {134931}) | {4})
    pos = {r: i for i, r in enumerate(rows)}
    with open(new_ids, 'x', encoding='ascii', newline='\n') as out:
        print('K28ROWS1 149155 92638 92638', file=out)
        out.writelines(f'{r}\n' for r in rows)
    with open(original_pivots, 'rb') as inp, open(subset_pivots, 'x', encoding='ascii', newline='\n') as out:
        if inp.readline().split() != [b'K28INACT1', b'149155', b'92638']:
            raise ValueError('bad original pivot header')
        print('K28INACT1 92638 92638', file=out)
        for line in inp:
            r, c = map(int, line.split())
            if r < -1:
                raise ValueError('not a unit pivot or inactivation')
            print(pos[r] if r >= 0 else r, c, file=out)


if __name__ == '__main__':
    main(*sys.argv[1:])
