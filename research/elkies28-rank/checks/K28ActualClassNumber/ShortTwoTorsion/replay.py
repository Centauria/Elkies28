"""Generate and independently check the actual K28 short two-torsion Lean proof.

No BNF candidate, regulator, ordinary generation, hrows or hpi is used. The
output comprises an explicit public Lake build, raw reports, and a separate
plain-text receipt directory. The main proof object is the real public module.
"""
from pathlib import Path
import argparse
import platform
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent

TERMINAL = ('Elkies28.K28ActualTwoTorsionShort.'
            'twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber')
HELPERS = (
    'K28SquareIdealPair',
    'K28IntegralTriple',
    'K28ShortCharacterRank',
    'K28ShortSquareRank',
    'K28ZModBinaryPower',
)


def lean_code(text):
    """Remove comment/docstring/string text while preserving line positions."""
    return re.sub(r'(?s)/-.*?-/|[^\S\n]*--[^\n]*|"(?:\\.|[^"\\])*"',
                  lambda match: '\n' * match.group(0).count('\n') or ' ', text)


def declared_names(path):
    """Expand every explicitly written public declaration in these modules."""
    stack = []
    names = []
    pattern = re.compile(
        r'^\s*(?:@\[[^]]+\]\s*)?(?:noncomputable\s+)?'
        r'(?:theorem|def|abbrev|instance|class|structure|lemma)\s+([^\s({\[:]+)')
    for line in lean_code(path.read_text(encoding='utf-8')).splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif line.startswith('end Elkies28.'):
            assert line.split(maxsplit=1)[1] == stack.pop()
        elif line.startswith(('private ', 'protected ', 'local ')):
            continue
        else:
            match = pattern.match(line)
            if match:
                names.append('.'.join(stack + [match.group(1)]))
    assert names and len(names) == len(set(names)), path
    assert not stack, path
    return names


def audit_source(source):
    text = source.read_text(encoding='utf-8')
    assert not re.search(r'(?m)^\s*(?:private\s+|protected\s+|local\s+)?'
                         r'(?:axiom|opaque|unsafe|implemented_by)\b', text)
    # Exclude comments, docstrings and strings. Prose may legitimately explain
    # why a forbidden decision shortcut is not used; Lean code may not use it.
    code = lean_code(text)
    for forbidden in ('sorry', 'admit', 'native_decide'):
        assert not re.search(r'\b' + forbidden + r'\b', code), forbidden
    if source.name != 'K28ActualTwoTorsionShort.lean':
        return
    for name in ('shortIdeal', 'shortIdeal_sq', 'short_nonsquares'):
        assert len(re.findall(r'(?m)^(?:noncomputable def|def|theorem) ' + name + r'\b', text)) == 1
    for directive in ('#print sig', '#print axioms', 'assert_axioms_only'):
        assert len(re.findall(r'(?m)^' + re.escape(directive) +
                              ' twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber$', text)) == 1
    print('STATIC_PROOF_AUDIT_OK forbidden_escapes=0 hidden_hrows_hpi=0')


def audit_lean(output, names):
    output = re.sub(r'(?m)^info: .*?:\d+:\d+:\s+', '', output)
    match = re.search(
        r'(?ms)^theorem (Elkies28\.K28ActualTwoTorsionShort\.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber)\s*:\s*'
        r'(20\s*≤\s*ClassCount\.twoRank\s+K28IntegralKernelObstruction\.OrdinaryClassGroup28\s*∧\s*)'
        r'(2\s*\^\s*20\s*∣\s*classNumber\s+K)\s*\n', output)
    assert match, 'the actual class-group lower-bound signature is not exactly established'
    depends = re.findall(r"(?m)^'([^']+)' depends on axioms: \[(.*?)\]", output, re.S)
    # Lake also replays diagnostics from cached imported modules. Select the
    # actual declaration; a total count over this mixed build log is irrelevant.
    selected = [entry for entry in depends if entry[0] == TERMINAL]
    assert len(selected) == 1, TERMINAL
    assert {x.strip() for x in selected[0][1].split(',')} == {
        'propext', 'Classical.choice', 'Quot.sound'}
    assert 'sorryAx' not in output
    block = '\n\n'.join(f'#print sig {name}\n'
                        f'#print axioms {name}' for name in names)
    block += '\nassert_axioms_only\n  ' + '\n  '.join(
        name for name in names) + '\n'
    return block, match.group(0)


def main():
    sys.stdout.reconfigure(encoding='utf-8', errors='strict')
    sys.stderr.reconfigure(encoding='utf-8', errors='strict')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path,
        help='new private directory for receipts and an expanded audit')
    args = parser.parse_args()
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError('all certificate assertions must be enabled')
    assert platform.python_implementation() == 'CPython'
    assert sys.version_info[:2] == (3, 12)
    sys.dont_write_bytecode = True
    root = HERE.parents[4]
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    sys.path.insert(0, str(HERE.parent / 'UnitSaturation'))
    from replay import PYTHON, invoke
    checker = HERE / 'verify_short.py'
    generator = HERE / 'generate_lean.py'
    source = root / 'proof/K28ActualTwoTorsionShort.lean'
    actual_module = 'K28ActualTwoTorsionShort'
    invoke([PYTHON, '-B', checker], output / '01-arithmetic.txt')
    invoke([PYTHON, '-B', generator, '--check'], output / '02-generator.txt')
    audit_source(source)
    names = declared_names(source)
    assert len(names) == 16, names
    for helper in HELPERS:
        helper_source = root / 'proof' / (helper + '.lean')
        audit_source(helper_source)
        names.extend(declared_names(helper_source))
    assert len(names) == 43 and len(set(names)) == len(names), names
    # This is the real public-module build and its registry check, not
    # a private copy masquerading as that object. The receipt distinguishes
    # a cold elaboration from a same-source accepting-cache build.
    invocation = [shutil.which('lake') or 'lake', 'build', actual_module]
    receipt = invoke(invocation, output / '03-lake-publish.txt')
    text = receipt.read_text(encoding='utf-8')
    audit = output / 'Audit.lean'
    block, terminal = audit_lean(text, names)
    audit.write_text('import ' + actual_module + '\nimport K28Audit.AxiomCheck\n\n' + block,
                     encoding='utf-8', newline='\n')
    receipt = invoke([shutil.which('lake') or 'lake', 'env', 'lean', '-j1', audit],
                     output / '04-expanded-audit.txt')
    expanded = receipt.read_text(encoding='utf-8')
    assert 'sorryAx' not in expanded and 'error:' not in expanded and 'error(' not in expanded
    for name in names:
        assert len(re.findall(r'(?m)^axioms ok: ' + re.escape(name) +
                              r' uses \[', expanded)) == 1, name
        raw = re.findall(r"(?m)^'" + re.escape(name) +
                         r"' depends on axioms: \[(.*?)\]", expanded, re.S)
        empty = re.findall(r"(?m)^'" + re.escape(name) +
                           r"' does not depend on any axioms$", expanded)
        assert len(raw) + len(empty) == 1, name
        if empty:
            continue
        assert {x.strip() for x in raw[0].split(',')} <= {
            'propext', 'Classical.choice', 'Quot.sound'}, (name, raw)
    for line in terminal.rstrip().splitlines():
        print(line)
    print(f'PUBLIC_DECLARATIONS={len(names)} main=16 helpers=27')
    print('RAW_TERMINAL_AXIOMS=propext Classical.choice Quot.sound')
    print('SHORT_TWO_TORSION_REPLAY_OK actual_twoRank_ge_20=true two_pow_20_divides_classNumber=true')
    print('NOT_YET_exact_classNumber_numeric_globalLeanIndex_oddPrimaryIntegration_hrows_hpi_connector')


if __name__ == '__main__':
    main()
