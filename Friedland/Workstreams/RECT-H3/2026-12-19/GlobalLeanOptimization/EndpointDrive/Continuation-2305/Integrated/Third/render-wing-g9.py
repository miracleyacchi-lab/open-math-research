"""Render G9 equality receipts that do not use the sealed matching/pencil/spare cases."""
import json, pathlib, sys
w=pathlib.Path(sys.argv[1]); roots=[]
def pencil(a,b,c,r):
 s=min(a,r//(c//2))
 return c%2==0 and s>=3 and 2*a*b<=2*r+s*(a+b-2)
for line in (w/'wing-pure-2305.jsonl').read_text().splitlines():
 a,b,r,x=json.loads(line); L=a+b-2; c=L+3; d=L+c
 E=a*b-r; s=max(i for i in range(a) if i*(L-i+1)<=E)
 if E!=s*(L-s+1):continue
 if (a*b%d)<=2 or (a*b%d)+1==d:continue
 if any(pencil(*d0,r) for d0 in [(a,b,c),(a,c,b),(b,c,a)]):continue
 if b*c<=r+r//a*(b+c-2) or a*c<=r+r//b*(a+c-2):continue
 roots.append((a,b,c,r,x))
mods=[]
for k in range(0,len(roots),3):
 m=f'ThirdWingG9PurePart{k//3}'; mods.append(m)
 out=['import ThirdGridReceiptBridgeNext','import Mathlib.Tactic.FinCases',
   'namespace RectangularH3.EarlyTransport46','set_option maxRecDepth 24000','set_option maxHeartbeats 32000000']
 for a,b,c,r,x in roots[k:k+3]:
  name=f'wing_g9_{a}_{b}'
  rows=", ".join("("+",".join(str(v) for v in row)+")" for row in x)
  out.extend([f'private def {name}_arr : List (ℕ × ℕ × ℕ) := [{rows}]',
    f'private theorem {name}_receipt : allocReceiptNext {a} {b} {r} {name}_arr := by',
    '  unfold allocReceiptNext',
    '  refine ⟨by decide +kernel, ?_, ?_⟩',
    '  · intro i','    fin_cases i <;> decide +kernel',
    '  · intro g','    fin_cases g <;> decide +kernel',
    f'theorem {name}_actual : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=',
    f'  grid_of_allocReceipt_next (by decide) {name}_receipt',
    f'#print axioms {name}_actual'])
 out.append('end RectangularH3.EarlyTransport46')
 (w/'src'/f'{m}.lean').write_text('\n'.join(out)+'\n')
prefix=pathlib.Path(sys.argv[2]).read_text()
chain=prefix.split('H3Exact ↔ Ends (',1)[1].split(' :=',1)[0][:-1]
out=[f'import {m}' for m in mods]+['import OfficialAfterArchiveWingConstructiveNext',
'namespace RectangularH3.Backwards107','open EarlyTransport46','',
'def thirdWingG9PureHit2305 : Scope := fun a b c =>',
'  c=a+b+1 ∧ ('+' ∨ '.join(f'(a={a} ∧ b={b})' for a,b,*_ in roots)+')','',
'theorem valid_third_wing_g9_pure_2305 : Valid thirdWingG9PureHit2305 := by',
'  intro a b c hs h',
'  rcases h with ⟨rfl, h⟩',
'  rcases h with '+' | '.join('⟨rfl,rfl⟩' for _ in roots)]
out += [f'  · exact wing_g9_{a}_{b}_actual' for a,b,*_ in roots]
out += ['','theorem official_after_third_wing_g9_pure_ends_2305 :',
  f'    H3Exact ↔ Ends (afterHit ({chain}) thirdWingG9PureHit2305) :=',
  '  official_after_archive_wing_constructive_ends_next.trans',
  '    ((all_iff_ends.symm.trans (afterHit_iff valid_third_wing_g9_pure_2305)).trans all_iff_ends)',
 '#print axioms valid_third_wing_g9_pure_2305',
 '#print axioms official_after_third_wing_g9_pure_ends_2305',
 'end RectangularH3.Backwards107']
(w/'src/OfficialAfterThirdWingG9Pure2305.lean').write_text('\n'.join(out)+'\n')
(w/'g9-ready.order').write_text('\n'.join(mods+['OfficialAfterThirdWingG9Pure2305'])+'\n')
(w/'wing-g9-accepted-input.json').write_text(json.dumps(roots,indent=1)+'\n')
