"""Generate the obligations for the original (a,m)=(13,23) certificate.

There are no external truth values in these proofs. Every product column
has to reduce to true in the Lean kernel. Run after finite/head_pack.py.
"""
from pathlib import Path
import sys

NS = 'ResearchVerification.Friedland.SquareH2.HeadCoreFactorPort'
HEADER = f'''namespace {NS}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
GROUPS = [(key, i, 32 if key in ('U','V') else 49)
          for key in 'UVR' for i in range(8)] + [('Z', None, 49)]


def group(key, i, blocks):
    tag = key if i is None else f'{key}{i}'
    f = f'test{key} concreteWords' + ('' if i is None else f' {i}')
    text = 'import Head13Data\nimport Head13Slices\n' + HEADER
    if tag=='U0':
        text = 'import Trial13\n' + text
    # Evaluate one column per declaration so kernel reduction never has to
    # normalize 13 products inside a single decision procedure.
    for b in range(blocks):
        for col in range(13):
            index = b * 13 + col
            proof = 'trialU' if tag=='U0' and index==0 else 'by decide +kernel'
            text += (f'theorem unit{tag}_{index} : '
                     f'{f} {index}=true := {proof}\n')
        text += (f'theorem col{tag}_{b} : ∀ j : Fin 13, '
                 f'{f} (finProdFinEquiv (({b} : Fin {blocks}),j))=true := by\n'
                 '  intro j\n  fin_cases j\n')
        text += ''.join(f'  · exact unit{tag}_{b*13+j}\n' for j in range(13))
    text += f'theorem done{tag} : Pass (n:={blocks}) ({f}) := by\n  intro b\n  fin_cases b\n'
    text += ''.join(f'  · exact col{tag}_{b}\n' for b in range(blocks))
    text += f'#print axioms done{tag}\nend {NS}\n'
    return 'Head13Columns'+tag, text


def generate():
    files = dict(group(*args) for args in GROUPS)
    last = ''.join(f'import {name}\n' for name in files) + HEADER
    last += '''theorem via_columns : SquareWidthAnchors.BoundedSquare 13 23 := by
  refine by_columns concreteWords ?_ ?_ ?_ doneZ
'''
    for key in 'UVR':
        last += '  · intro i\n    fin_cases i\n'
        last += ''.join(f'    · exact done{key}{i}\n' for i in range(8))
    last += f'#print axioms via_columns\nend {NS}\n'
    files['Head13Complete'] = last
    return files


def emit(work):
    for dep in ['Head13Slices', 'Head13Data']:
        if not (work/(dep+'.lean')).is_file():
            raise FileNotFoundError(dep+'.lean')
    for name, text in generate().items():
        (work/(name+'.lean')).write_text(text)


if __name__ == '__main__':
    emit(Path(sys.argv[1]))
