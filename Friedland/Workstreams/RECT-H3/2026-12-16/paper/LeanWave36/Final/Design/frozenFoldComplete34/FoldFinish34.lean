import FoldJoin34
import ShearThinBudget34

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem thin_loss {a b q t r s : ℕ} (hab : a≤b) (hq : 4≤q) (hta : t≤a)
    (ht : 3*t=q+1) (hcost : 3*(a*b)+s=3*r+q*L a b)
    (hbad : ¬tailCost a b q≤r) : L a b+s<3*t*(t-1) := by
  let x := a-t
  let y := b-t
  have hx : t+x=a := Nat.add_sub_of_le (by omega)
  have hy : t+y=b := Nat.add_sub_of_le (by omega)
  have hkey : 3*(t+x*y)+3*t*L a b=3*(a*b)+3*t*(t-1) := by
    have eq : L a b=2*(t-1)+x+y := by unfold L;omega
    rw [eq,←hx,←hy]
    have e : t=(t-1)+1 := by omega
    generalize t-1=w at *
    rw [e]
    ring
  have eq : 3*t*L a b=q*L a b+L a b := by rw [ht,Nat.add_mul,Nat.one_mul]
  have ht' : (q+1)/3=t := by omega
  unfold tailCost at hbad
  rw [ht'] at hbad
  change ¬t+x*y≤r at hbad
  omega

theorem all_sharp {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b)
    (hc : L a b<c) (hr : r=expected a b c)
    (hq : a<q) (hmax : 2*q<3*a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hbad : ¬Ready29 a b c q r)
    (H : TripleData a b r q) : GridSpan a b c r := by
  by_cases good : 3*a≠2*q+5 ∧ 3*a≠2*q+8 ∨ tailCost a b q≤r
  · exact sharp_price ha hab hc hr hq hmax hcost hbad good H
  let s := 3*r+q*L a b-3*(a*b)
  let t := (q+1)/3
  unfold Ready29 at hbad
  have he : 3*r=c*q+1 := by omega
  have ht : 3*t=q+1 := by unfold t;omega
  have hc3 : c%3=1 := by omega
  have hs : 3*(a*b)+s=3*r+q*L a b := Nat.add_sub_of_le hcost
  have loss := thin_loss hab (by omega) (by omega) ht hs (fun h => good (.inr h))
  have hceil : r*(L a b+c)<a*b*c+(L a b+c) := by rw [hr];exact expected_upper31 (by omega)
  have e : 3*(r*(L a b+c))=3*(a*b*c)+L a b+c*s := by
    calc
      _ = (3*r)*L a b+3*r*c := by ring
      _ = (c*q+1)*L a b+3*r*c := by rw [he]
      _ = (3*r+q*L a b)*c+L a b := by ring
      _ = _ := by rw [←hs];ring
  have hs4 : s≤4 := by
    by_contra h
    have hx := Nat.mul_le_mul_left c (show 5≤s by omega)
    omega
  have hbase : 3*a*b+s=q*(L a b+c)+1 := by rw [Nat.mul_assoc 3 a b,hs,he];ring
  have wall (z : ℕ) (hza : z+2*q=3*a) : 2*q*a+1≤z*b+3*q+s := by
    have h := Nat.mul_le_mul_left q (show (a+b)*2+1≤L a b+c+4 by unfold L at *;omega)
    have e : q*((a+b)*2+1)=2*q*a+2*q*b+q := by ring
    have e' : q*(L a b+c+4)=q*(L a b+c)+4*q := by ring
    have hz : z*b+2*q*b=3*a*b := by rw [←Nat.add_mul,hza]
    omega
  have hc4 : 4≤c := by unfold L at hc;omega
  rcases (show a=2*t+1 ∨ a=2*t+2 by omega) with h|h
  · have G := PencilBudget31.thin_5 hq h ht.symm rfl hc hc3 hs4 (wall 5 (by omega)) hbase loss
    exact folded_price (.inl h) hq ht.symm hs hc4 hc3 he G.1 ⟨fun _ => G.2,by omega⟩ H
  have G := PencilBudget31.thin_8 hq h ht.symm rfl hc hc3 hs4 (wall 8 (by omega)) hbase loss
  exact folded_price (.inr h) hq ht.symm hs hc4 hc3 he G.1 ⟨by omega,fun _ => G.2⟩ H

#print axioms thin_loss
#print axioms all_sharp
end RectangularH3.ShortPencil.Steiner.Directed.Shear
