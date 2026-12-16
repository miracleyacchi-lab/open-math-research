import DoubleAssemble31
import CompressedCeiling31
import CompressedCore31

/-! On the official ceiling and the long side c>L, the two unpadded
triple inequalities suffice. No separate residue, owner parity, head-fit
or singleton-tail hypothesis is required. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open Four.Double

theorem three_compressed {a b r q n g h d f u v : ℕ}
    (hab : a≤b) (hq : 3≤q) (hqa : q≤a)
    (ha : a=rows n g h d) (hb : b=cols n g h f)
    (hcost : 3*(a*b)≤3*r+q*L a b)
    (hcost4 : 4*(a*b)+4*pairs g h+2*h≤4*r+count n g h*L a b)
    (hm : u*q+v*count n g h≤r) : GridSpan a b (3*u+4*v) r := by
  classical
  have hM : u*Fintype.card (Fin q)+v*Fintype.card (Owner n g h)≤r := by
    rwa [Fintype.card_fin,card_owner]
  have hG := Hetero.join_mix hM (moment (t:=q)) (dir (n:=n) (g:=g) (h:=h))
    (triple_local hq hqa (hqa.trans hab) hcost)
    (Four.Double.actual_local ha hb hcost4)
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_comm v 4] using hG

theorem repair_compressed {a b c r q : ℕ} (hab : a≤b)
    (hc : L a b<c) (hr : r=expected a b c) (hq : 4≤q) (hqa : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hbad : ¬Ready30 a b c q r) :
    GridSpan a b c r := by
  obtain ⟨s,t,hc3,hfit,hqt,hs,he,hbase,hloss⟩ :=
    sharp_data31 hab hc hr hq hqa hcost hbad
  obtain ⟨n,g,h,d,f,ha,hb,hz,hcost4⟩ :=
    PencilBudget31.compressed_layout hab hq hqa rfl hc hc3 hfit hqt hs he hbase hloss
  let u := (c-4)/3
  have hcv : c=3*u+4*1 := by unfold u; unfold L at hc; omega
  change 3*count n g h=4*q+1 at hz
  have hbudget : 3*(u*q+1*count n g h)=c*q+1 := by
    calc
      _ = 3*u*q+3*count n g h := by ring
      _ = _ := by rw [hz,hcv]; ring
  rw [hcv]
  exact three_compressed (n:=n) (g:=g) (h:=h) (d:=d) (f:=f)
    hab (by omega : 3≤q) hqa ha hb hcost hcost4 (by omega)

theorem long_grid31 {a b c r q : ℕ} (hab : a≤b)
    (hc : L a b<c) (hr : r=expected a b c) (hq : 4≤q) (hqa : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) : GridSpan a b c r := by
  by_cases h : Ready30 a b c q r
  · exact all_residues_grid30 hab (by unfold L at hc;omega) hq hqa hcost hm h
  exact repair_compressed hab hc hr hq hqa hcost h

#print axioms three_compressed
#print axioms repair_compressed
#print axioms long_grid31
end RectangularH3.ShortPencil.Steiner.Directed
