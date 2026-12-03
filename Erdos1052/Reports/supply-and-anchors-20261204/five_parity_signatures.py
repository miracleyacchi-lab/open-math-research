"""Rebuild the marked finite Lean input from the integer prime-path enumeration."""
from collections import Counter
from pathlib import Path

from verify_five_binary import complete_geometries, v2


def input_chunks():
    pieces = []
    for a in range(12,55,2):
        by_signature = Counter()
        for paths in complete_geometries(a)[2]:
            if max(map(max,paths)) <= 20000:
                continue
            # The per-root restriction on odd parity is recorded before sorting.
            roots = sorted((v2(run[0]+1),run[0]%3 != 2) for run in paths[2:])
            h1,h2,h3 = (h for h,_ in roots)
            mask = sum(1 << i for i,(_,allowed) in enumerate(roots) if allowed)
            extensions = sum(len(run)-1 for run in paths[1:])
            by_signature[(extensions,h1,h2,h3,mask)] += 1
        if not by_signature:
            continue
        lines = [f'  ⟨{a}, {ext}, {h1}, {h2}, {h3}, {mask}, {count}⟩'
                 for (ext,h1,h2,h3,mask),count in sorted(by_signature.items())]
        pieces.append(f'def rows{a} : List Row := [\n'+',\n'.join(lines)+']')
    return '\n\n'.join(pieces)


def main():
    lean = Path(__file__).with_name('FiveParity.lean').read_text()
    start = '-- BEGIN EXTRACTED SIGNATURES\n'
    end = '\n-- END EXTRACTED SIGNATURES'
    observed = lean.split(start,1)[1].split(end,1)[0]
    expected = input_chunks()
    assert observed == expected, 'Lean input differs from complete source-path enumeration'
    print('FiveParity.lean input matches the regenerated signature histogram.')


if __name__ == '__main__':
    main()
