#!/usr/bin/env python3
"""Rebuild exact Lean GF2Data modules, refusing to overwrite other content."""
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from replay_binary import POINTS as A, inverse
from replay_more import POINTS as B

def render(a,b,c,pts):
    r = len(pts)
    name = f'F{a}_{b}_{c}'
    fields = inverse(a,b,c,pts)
    result = '''import PackedGF2

/-! The six integers encode first the point coordinates, then simultaneous
velocity words for every basis tensor. All bit identities reduce in the kernel. -/

namespace RectangularH3.Binary

'''
    result += f'def {name} : Data :=\n'
    result += '  ⟨'+',\n   '.join(hex(v) for v in fields)+'⟩\n\n'
    if a>4 or a*b*c>256:
        result += 'set_option exponentiation.threshold 1024 in\n'
    result += f'''set_option maxHeartbeats {2000000 if a==4 else 4000000} in
theorem {name}_verified : check {name} {a} {b} {c} {r} = true := by rfl

#print axioms {name}_verified

end RectangularH3.Binary
'''
    return result.encode('utf-8')

def main():
    p = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent
    p.mkdir(parents=True,exist_ok=True)
    for (a,b,c),pts in sorted({**A,**B}.items()):
        file = p / f'GF2Data{a}_{b}_{c}.lean'
        content = render(a,b,c,pts)
        if file.exists():
            if file.read_bytes()!=content:
                raise RuntimeError('Refusing to overwrite '+str(file))
        else:
            with file.open('xb') as fp:
                fp.write(content)
        print('OK',file.name,len(content))
if __name__=='__main__':
    main()

