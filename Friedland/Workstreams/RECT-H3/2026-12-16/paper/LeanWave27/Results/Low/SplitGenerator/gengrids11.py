from pathlib import Path
import sys,re
tag=sys.argv[1]
MOD='AopRoute11'+tag
raw=Path(MOD+'.lean').read_text()
keys=[tuple(map(int,m)) for m in re.findall(r'^theorem route_11_(\d+)_(\d+) : Route 11 \d+ \d+ (\d+) 0 0 0',raw,re.M)]
assert len(keys)>0 and len({(b,c-b) for b,c,r in keys})==len(keys)
s=f'''import {MOD}
import SplitFin26
import SplitGridBridge26
import SplitLeaf26

namespace RectangularH3.SubmissionWave26
open Split26 SplitRoute26
set_option maxRecDepth 4096
set_option maxHeartbeats 64000000
'''
for b,c,r in keys:
 s+=f'''theorem eleven_grid_{b}_{c} : GridSpan 11 {b} {c} {r} :=
  grid_of_realized (route_sound small_realized route_11_{b}_{c})

'''
s+=f'def elevenChecked{tag} : List (ℕ × ℕ) := ['+', '.join(str((b,c-b)) for b,c,r in keys)+']\n'
s+=f'''theorem eleven_checked{tag} (b d : ℕ) (h : (b,d) ∈ elevenChecked{tag}) :
    GridSpan 11 b (b+d) (expected 11 b (b+d)) := by
  simp only [elevenChecked{tag}, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with '''+' | '.join('⟨rfl,rfl⟩' for b,c,r in keys)+'\n'
for b,c,r in keys:s+=f'  · exact eleven_grid_{b}_{c}\n'
s+=f'\n#print axioms eleven_checked{tag}\nend RectangularH3.SubmissionWave26\n'
Path('AopGrid11'+tag+'.lean').write_text(s)
