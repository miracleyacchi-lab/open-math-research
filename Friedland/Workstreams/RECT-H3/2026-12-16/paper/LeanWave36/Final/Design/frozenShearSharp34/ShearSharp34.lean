import ShearArithmetic34
import DoubleGate31

/-! A size-independent way to join an arbitrary verified three-plane chart
to a singleton or a compressed four-plane chart in the sharp residue. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open MvPolynomial
namespace Shear

def TripleData (a b r q : ℕ) : Prop :=
  ∃ (P : Type) (fp : Fintype P), letI := fp; ∃ (mark : P → Fin 3 → ℂ),
    Fintype.card P=q ∧ ∀ e : P ↪ Fin r, ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix e mark).map (eval p)).mulVec

theorem one_tail {a b c r q t : ℕ} (hab : a≤b)
    (hta : t≤a) (ht : 3*t=q+1) (hc : c%3=1) (he : 3*r=c*q+1)
    (h1 : t+(a-t)*(b-t)≤r) (H : TripleData a b r q) : GridSpan a b c r := by
  classical
  obtain ⟨P,fP,mark,hP,F⟩ := H
  let : Fintype P := fP
  let u := c/3
  have hcv : c=3*u+1 := by unfold u;omega
  have hbudget : 3*(u*q+1*t)=c*q+1 := by
    calc
      _ = 3*u*q+3*t := by ring
      _ = _ := by rw [ht,hcv];ring
  have hm : u*Fintype.card P+1*Fintype.card (Fin t)≤r := by
    rw [hP,Fintype.card_fin];omega
  have G := Hetero.join_mix hm mark (Single.mark (t:=t)) F
    (Single.actual_local hta (hta.trans hab) h1)
  rw [hcv]
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_one] using G

theorem four_tail {a b c r q n g h d f : ℕ}
    (ha : a=Four.Double.rows n g h d) (hb : b=Four.Double.cols n g h f)
    (hc : 4≤c) (hc3 : c%3=1) (he : 3*r=c*q+1)
    (hq : 3*Four.Double.count n g h=4*q+1)
    (h4 : 4*(a*b)+4*Four.Double.pairs g h+2*h≤4*r+Four.Double.count n g h*L a b)
    (H : TripleData a b r q) : GridSpan a b c r := by
  classical
  obtain ⟨P,fP,mark,hP,F⟩ := H
  let : Fintype P := fP
  let u := (c-4)/3
  have hcv : c=3*u+4*1 := by unfold u;omega
  have hbudget : 3*(u*q+1*Four.Double.count n g h)=c*q+1 := by
    calc
      _ = 3*u*q+3*Four.Double.count n g h := by ring
      _ = _ := by rw [hq,hcv];ring
  have hm : u*Fintype.card P+1*Fintype.card (Four.Double.Owner n g h)≤r := by
    rw [hP,Four.Double.card_owner];omega
  have G := Hetero.join_mix hm mark (Four.Double.dir (n:=n) (g:=g) (h:=h)) F
    (Four.Double.actual_local ha hb h4)
  rw [hcv]
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_comm 1 4] using G

theorem half_tail {a b c r t : ℕ} (ha : a=2*t) (hpos : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) : t+(a-t)*(b-t)≤r := by
  have he : a+b+c-2=L a b+c := by unfold L at *;omega
  have hx : a*b*c≤(L a b+c)*r := by
    rw [hr,←he]
    exact (ceilDiv_le_iff_le_mul (show 0<a+b+c-2 by omega)).mp le_rfl
  have hy : t*b≤r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<L a b+c by omega)
    calc
      _ ≤ (c+c)*(t*b) := Nat.mul_le_mul_right _ (by omega)
      _ = a*b*c := by rw [ha];ring
      _ ≤ _ := hx
  have ht : 1≤t ∨ t=0 := by omega
  rcases ht with ht | ht
  · have hz := Nat.mul_le_mul_left t (show b-t+1≤b by omega)
    rw [Nat.mul_add,Nat.mul_one] at hz
    rw [show a-t=t by omega]
    omega
  rw [ht] at ha ⊢
  simp [ha]

theorem sharp_price {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b)
    (hc : L a b<c) (hr : r=expected a b c)
    (hq : a<q) (hmax : 2*q<3*a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hbad : ¬Ready29 a b c q r)
    (hcaveat : 3*a≠2*q+5 ∧ 3*a≠2*q+8 ∨ tailCost a b q≤r)
    (H : TripleData a b r q) : GridSpan a b c r := by
  let s := 3*r+q*L a b-3*(a*b)
  let t := (q+1)/3
  unfold Ready29 at hbad
  have he : 3*r=c*q+1 := by omega
  have ht : 3*t=q+1 := by unfold t;omega
  have hc3 : c%3=1 := by omega
  by_cases htail : tailCost a b q≤r
  · exact one_tail hab (by omega : t≤a) ht hc3 he htail H
  have hsize : 2*q+11≤3*a := by
    have hv := hcaveat.resolve_right htail
    by_cases h : a=2*t
    · exact (htail (half_tail h ha hab hc hr)).elim
    omega
  have hs : 3*(a*b)+s=3*r+q*L a b := Nat.add_sub_of_le hcost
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
  obtain ⟨n,g,h,d,f,hA,hB,hz,h4⟩ := PencilBudget31.shear_layout hq hsize rfl hc hc3 ht.symm hs4 he hbase
  exact four_tail (n:=n) (g:=g) (h:=h) (d:=d) (f:=f) hA hB (by unfold L at hc;omega) hc3 he hz h4 H

#print axioms one_tail
#print axioms four_tail
#print axioms half_tail
#print axioms sharp_price
end Shear
end RectangularH3.ShortPencil.Steiner.Directed
