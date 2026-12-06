"""Generate genuine, bounded Lean proofs at the other two primes above 3.
All row arithmetic is checked with exact Python integers, then checked again
in Lean by ordinary kernel `decide`.  Only the aggregate product is claimed
square; individual factors generally are not square at the local prime.
"""
from pathlib import Path
import json, math, time
import generate_p3_rows as base

OUT = Path(__file__).resolve().parent

def rows_for(data, root):
    result = []
    for a, n in data:
        b = n + 1
        r, N = root, 1
        while True:
            F = a * base.c1 - b * (base.k + r)
            e, u = base.vp3(F)
            if e + 1 <= N:
                break
            N = e + 1
            r, hval = base.hensel_root(r, N)
        F = a * base.c1 - b * (base.k + r)
        e, u = base.vp3(F)
        assert e + 1 <= N
        d = 1 if u % 3 == 1 else -1
        assert u % 3 in (1, 2)
        q = (F - 3 ** e * d) // 3 ** (e + 1)
        assert F == 3 ** e * d + 3 ** (e + 1) * q
        assert (r ** 3 + base.A * r + base.C) % 3 ** N == 0
        assert (3 * r * r + base.A) % 3 != 0
        result.append(dict(a=a, n=n, r=r, q=q, e=e, d=d, N=N))
    assert sum(x['e'] for x in result) % 2 == 0
    assert math.prod(x['d'] for x in result) == 1
    return result

def row(r):
    return '{ a := %s, n := %s, r := %s, q := %s, e := %s, d := %s, depth := %s }' % tuple(
        r[k] for k in ('a', 'n', 'r', 'q', 'e', 'd', 'N'))

def generate(witness, root, rows):
    prefix = f'{witness}P3R{root}'
    interface = f'root{root}Interface'
    vname = f'Elkies28.K28Evenness.Prime3Root{root}.v'
    source_chunks = [rows[i:i + 256] for i in range(0, len(rows), 256)]
    chunks, sources = [], []
    current, current_sources = [], []
    for i, rs in enumerate(source_chunks):
        current.append(rs)
        current_sources.append(i)
        if sum(r['e'] for rr in current for r in rr) % 2 == 0 and math.prod(
                r['d'] for rr in current for r in rr) == 1:
            chunks.append(current)
            sources.append(current_sources)
            current, current_sources = [], []
    assert not current
    print(witness, 'root', root, 'groups', len(chunks), 'sum e', sum(r['e'] for r in rows),
          'negative digits', sum(r['d'] < 0 for r in rows), 'max depth', max(r['N'] for r in rows))
    lines = ['import P3AnyRoot', '', 'open scoped nonZeroDivisors',
             'open Elkies28.K28KummerWitnessData NumberField', 'noncomputable section',
             'namespace Elkies28.P3LocalSquares', 'set_option maxRecDepth 1000000',
             'set_option maxHeartbeats 0', '']
    for i, rs in enumerate(chunks):
        name = f'{prefix}Group{i:03d}'
        lines.append(f'def {name} : List (List Row) := [')
        lines.append(',\n'.join('  [' + ',\n'.join(row(r) for r in rr) + ']' for rr in rs))
        lines.append(']\n')
        E = sum(r['e'] for rr in rs for r in rr)
        D = math.prod(r['d'] for rr in rs for r in rr)
        assert E % 2 == 0 and D == 1
        original = [f'{witness}_chunk_{j:03d}' for j in sources[i]]
        original_list = '[' + ','.join(original) + '].flatten'
        lines += [
            f'lemma {name}_data : {name}.flatten.map (fun x => (x.a, x.n)) = {original_list} := by decide +kernel',
            f'lemma {name}_valid : ∀ x ∈ {name}.flatten, x.Valid {interface} := by decide +kernel',
            f'lemma {name}_E : ({name}.flatten.map (fun x => x.e)).sum = 2 * {E // 2} := by decide',
            f'lemma {name}_D : ({name}.flatten.map (fun x => x.d)).prod = 1 := by decide',
            f'theorem {name}_square : IsSquare (algebraMap K28Cubic.K (New.LocField {vname})',
            f'    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct ({name}.flatten.map (fun x => (x.a, x.n)))))) := by',
            f'  apply isSquare_integralProduct_of_rows {interface} {name}.flatten {E // 2} {name}_valid _ {name}_E',
            f'  change (({name}.flatten.map (Int.castRingHom (𝓞 K28Cubic.K) ∘ (fun x => x.d))).prod) = 1',
            f'  rw [← List.map_map, ← map_list_prod, {name}_D]',
            '  norm_num', '']
    lines += [f'def {prefix}Groups : List (List (List Row)) := [',
              ',\n'.join(f'{prefix}Group{i:03d}' for i in range(len(chunks))), ']\n',
              f'def {prefix}SourceGroups : List (List (List (ℤ × ℕ))) := [',
              ',\n'.join('[' + ','.join(f'{witness}_chunk_{j:03d}' for j in sources[i]) + ']' for i in range(len(chunks))),
              ']\n',
              f'lemma {prefix}Groups_data : {prefix}Groups.map (fun group => group.flatten.map (fun x => (x.a, x.n))) = {prefix}SourceGroups.map List.flatten := by',
              f'  simp only [{prefix}Groups, {prefix}SourceGroups, List.map_cons, List.map_nil,']
    lines += [f'    {prefix}Group{i:03d}_data,' for i in range(len(chunks) - 1)]
    lines += [f'    {prefix}Group{len(chunks) - 1:03d}_data', '  ]',
              f'lemma {prefix}SourceGroups_data : {prefix}SourceGroups.flatten = {witness}_chunks := by',
              f'  simp only [{prefix}SourceGroups, {witness}_chunks, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]',
              f'lemma {prefix}_rows_data : {prefix}Groups.flatten.flatten.map (fun x => (x.a, x.n)) = {witness}_data := by',
              '  calc',
              f'    _ = {prefix}SourceGroups.flatten.flatten := double_map_flatten_eq_flatten_flatten _ _ {prefix}Groups_data',
              f'    _ = {witness}_data := by rw [{prefix}SourceGroups_data, {witness}_data]',
              f'theorem {witness}_p3r{root}_isSquare : IsSquare (algebraMap K28Cubic.K (New.LocField {vname})',
              f'    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K {witness}_integral)) := by',
              f'  rw [{witness}_integral, ← {prefix}_rows_data]',
              f'  apply isSquare_integralProduct_of_groups {interface} {prefix}Groups',
              '  intro group hgroup',
              f'  simp only [{prefix}Groups, List.mem_cons, List.mem_singleton] at hgroup',
              '  rcases hgroup with ' + ' | '.join(f'h{i}' for i in range(len(chunks) - 1)) + ' | hlast']
    for i in range(len(chunks) - 1):
        lines += ['  · subst group', f'    exact {prefix}Group{i:03d}_square']
    lines += ['  · simp only [List.not_mem_nil, or_false] at hlast', '    subst group', f'    exact {prefix}Group{len(chunks) - 1:03d}_square',
              f'#print axioms {witness}_p3r{root}_isSquare', 'end Elkies28.P3LocalSquares', '']
    path = OUT / f'P3{witness.capitalize()}Root{root}Full.lean'
    path.write_text('\n'.join(lines), encoding='utf8')
    print('WROTE', path, path.stat().st_size, 'bytes')

start = time.time()
allrows = {}
for root in (0, 1):
    for witness in ('chi110', 'chi101'):
        rows = rows_for(base.data[witness], root)
        allrows[f'{witness}-r{root}'] = rows
        generate(witness, root, rows)
(OUT / 'p3-r0-r1-rows.json').write_text(json.dumps(allrows, separators=(',', ':')))
print('ALL_EXACT_PYTHON_DATA elapsed', time.time() - start)
