from pathlib import Path
import numpy as np
import sys,re
o=Path(__file__).resolve().parent
a=int(sys.argv[1]);b=int(sys.argv[2])
assert 46<=a<b<=392 and b-a<=4
if (o/'log/D8LargeCentral2x21732.accepted').exists() and max(a,12)<min(b,14):
 raise SystemExit('Would repeat the two accepted central-test columns. Use the exact complement.')
from itertools import chain
for rec in chain((o/'log').glob('D8LargePanel0R*1703.accepted'),
                 (o.parents[1]/'h3-publish-1703/D8Mixed/log').glob('D8LargePanel0R*1703.accepted'),
                 (o.parents[1]/'h3-publish-1732/D8Mixed/log').glob('D8LargePanel0R*1703.accepted')):
 hit=re.fullmatch(r'D8LargePanel0R(\d+)To(\d+)1703',rec.stem)
 if hit:
  left,right=map(int,hit.groups())
  if max(a,left)<min(b,right): raise SystemExit('Overlaps accepted panel rows; retained fixed source')
stage=o.parents[1]
r=np.load(stage/'h3-publish-1522/Mixed/D8-large-donor-eliminated.npz')
u=r['I'][a:b]; m=r['M'][:,:8]
masses=u@m
z=(np.arange(a,b)[:,None]==np.arange(8)[None,:])
assert np.array_equal(masses%1009,z)
q=masses//1009
assert np.max(q)<2**19
def pack(v,w):return hex(sum(int(x)<<(w*i) for i,x in enumerate(v.flat)))
source=f'''import D8LargePanelActual1624

namespace RectangularH3.D8Coordinate.Large1624.Panel.R{a}To{b}
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
abbrev Ri := Fin {b-a}

private def uWord : Nat := {pack(u,10)}
private def qWord : Nat := {pack(q,19)}
def weight (r : Ri) (j : Dt × Qt) : Nat :=
  word uWord 10 (392*r.val+49*j.1.val+j.2.val) % 1009
def carry (r : Ri) (k : Gt) : Nat :=
  word qWord 19 (8*r.val+k.val)
def target (r : Ri) (k : Gt) : Nat := if {a}+r.val=k.val then 1 else 0

theorem arithmetic : ∀ (r : Ri) (k : Gt),
    (∑ j : Dt × Qt, (weight r j : ZMod 1009) * (rr j k : ZMod 1009)) =
    (target r k : ZMod 1009) := by
  refine zmod_matmul_of_exact_packed_rows1312 (B := 2^29) (p := 1009)
    (by decide) weight rr target carry ww ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · intro r k
    calc
      _ ≤ ∑ _ : Dt × Qt, 1008*1008 := Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      _ < 2^29 := by decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem actual (r : Ri) (k : Gt) :
    (∑ j : Dt × Qt, (weight r j : ZMod 1009) *
      donorReduced1522 L H pi eta j (col k)) = (target r k : ZMod 1009) := by
  simp_rw [actual_D8_large_panel_readback1624]
  exact arithmetic r k
#print axioms actual
end RectangularH3.D8Coordinate.Large1624.Panel.R{a}To{b}
'''
stem=f'D8LargePanel0R{a}To{b}1703'
assert not (o/'log'/f'{stem}.accepted').exists()
(o/f'{stem}.lean').write_text(source)
