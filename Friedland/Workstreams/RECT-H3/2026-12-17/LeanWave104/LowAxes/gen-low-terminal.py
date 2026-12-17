from pathlib import Path
t='''import SixEightGapThreeRoutes104
import SplitFin26
import SplitGridBridge26
import SplitLeaf26
import Lean.Elab.Tactic.Omega

namespace RectangularH3
open Split26 SplitRoute26

'''
for a in (6,7,8):
    t+=f'''theorem third_gap_low_widths_{a}_104 (b : Nat) (hlo : {a}≤b) (hhi : b≤{a+12}) :
    GridSpan {a} b ({a}+b+1) (expected {a} b ({a}+b+1)) := by
'''
    q=range(a,a+13)
    t+='  have h : '+' ∨ '.join(f'b={i}' for i in q)+' := by omega\n'
    t+='  rcases h with '+' | '.join('rfl' for _ in q)+'\n'
    for i in q:t+=f'  · exact grid_of_realized (route_sound small_realized route_{a}_{i}_{a+i+1})\n'
    t+=f'\n#print axioms third_gap_low_widths_{a}_104\n\n'
t+='end RectangularH3\n'
Path('SixEightGapThree104.lean').write_text(t)
