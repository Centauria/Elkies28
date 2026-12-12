"""Fresh independent signature/axiom replay for the three joint-cover theorems."""
from pathlib import Path
import argparse
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'K28ActualClassNumber/UnitSaturation'))
from replay import PYTHON, invoke  # noqa: E402

NAMES = (
    'k28_jointUnitCharacterCover_of_unitSquareCover',
    'k28_jointUnitCharacterCover_rankTwoSignedFundSystem',
    'k28_jointUnitCharacterCover_signedUnitFamily_of_pair_and_cross',
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path,
        help='a new private receipt/object directory')
    args = parser.parse_args()
    if sys.flags.optimize:
        raise RuntimeError('Python assertions are mandatory')
    root = HERE.parents[3]
    source = root / 'proof/K28JointUnitCharacterCover.lean'
    text = source.read_text(encoding='utf-8')
    for name in NAMES:
        for directive in ('#print sig', '#print axioms', 'assert_axioms_only'):
            assert len(re.findall(r'(?m)^\s*' + re.escape(directive) + ' ' + name + '$', text)) == 1
        assert len(re.findall(r'(?m)^theorem ' + name + r'\b', text)) == 1
    assert not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe|implemented_by)\b', text)
    for word in ('sorry', 'admit', 'native_decide'):
        assert not re.search(r'\b' + word + r'\b', text)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lean = invoke([shutil.which('lake') or 'lake', 'env', 'lean', '-j1', '-o',
                   out / 'K28JointUnitCharacterCover.olean', source], out / '01-source.txt')
    output = lean.read_text(encoding='utf-8')
    for name in NAMES:
        full = 'Elkies28.K28JointUnitCharacterCover.' + name
        assert re.search(r'(?m)^theorem ' + re.escape(full) + r'(?:\.\{[^}\n]+\})?\s*:', output), name + ': missing signature'
        raw = re.findall(r"(?m)^'([^']+)' depends on axioms: \[(.*?)\]", output, re.S)
        selected = [(n, a) for n, a in raw if n == full]
        assert len(selected) == 1, (name, 'raw axiom report')
        assert {part.strip() for part in selected[0][1].split(',')} == {
            'propext', 'Classical.choice', 'Quot.sound'}, selected
        assert re.search(r'(?m)^axioms ok: ' + re.escape(full) +
                         r' uses \[propext,\s*Classical.choice,\s*Quot.sound\]$', output), name
    assert not re.search(r'(?m)error:|sorryAx|axioms REJECTED', output)
    invoke([shutil.which('lake') or 'lake', 'build', 'K28CheckedCharacterPrimes',
            'K28JointUnitCharacterCover'], out / '02-consumers.txt')
    print('JOINT_COVER_REPLAY_OK public_theorems=3 raw_axioms=3 assert_axioms_only=3')
    print('focus=actual K28 local characters and a genuine Dirichlet unit cover; '
          'character and unit generator indices are independent')
    print('NOT_YET concrete class-number equality or a numeric presented-index certificate')


if __name__ == '__main__':
    main()
