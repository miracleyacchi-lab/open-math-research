"""Split the deterministic renderer's whole-C9 source into five finite tiles
and a true join. Does not rerun already accepted tiles."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
b=p.read_text()
b=b.replace('win0_C9_actual_tape1248 (j : Fin 34) :\n    win0CRead 9 j = win0C9Tape1248 j','win0_C9_actual_tile0_1248 (j : Fin 8) :\n    win0CRead 9 (Fin.castLE (by decide : 8 ≤ 34) j) =\n      win0C9Tape1248 (Fin.castLE (by decide : 8 ≤ 34) j)').replace('#print axioms win0_C9_actual_tape1248','#print axioms win0_C9_actual_tile0_1248')
assert 'tile0' in b
p.with_name('BandPilotWin0C9Tile01248.lean').write_text(b)
for k in range(1,5):
    start=k*8
    s=b.replace('import BandPilotWindow0Row9Sparse1226','import BandPilotWin0C9Tile01248')
    i=s.index('def win0C9Tape1248'); j=s.index('theorem win0_C9_actual_tile0_1248')
    s=s[:i]+s[j:]
    s=s.replace('tile0_', f'tile{k}_').replace('j : Fin 8', f'j : Fin {min(8,34-start)}').replace('(Fin.castLE (by decide : 8 ≤ 34) j)', f'(⟨{start}+j.val, by omega⟩ : Fin 34)')
    p.with_name(f'BandPilotWin0C9Tile{k}1248.lean').write_text(s)
s='\n'.join(f'import BandPilotWin0C9Tile{i}1248' for i in range(5))
s+='''

namespace RectangularH3.LowDeficit.BAND
theorem win0_C9_actual_tape1248 (j : Fin 34) :
    win0CRead 9 j = win0C9Tape1248 j := by
  fin_cases j
'''
s+='\n'.join(f'  · exact win0_C9_actual_tile{i//8}_1248 {i%8}' for i in range(34))
s+='\n#print axioms win0_C9_actual_tape1248\nend RectangularH3.LowDeficit.BAND\n'
p.with_name('BandPilotWin0C9TapeJoined1248.lean').write_text(s)
