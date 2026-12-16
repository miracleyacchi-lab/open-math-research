import SingleLocal30
import FourGate30

namespace RectangularH3.ShortPencil.Steiner.Directed

theorem one_three {a b r q t u v : ℕ} (hab : a≤b)
    (hq : 3≤q) (hqa : q≤a) (hta : t≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hcost1 : t+(a-t)*(b-t)≤r)
    (hm : u*q+v*t≤r) : GridSpan a b (3*u+v) r := by
  classical
  have hM : u*Fintype.card (Fin q)+v*Fintype.card (Fin t)≤r := by
    simpa only [Fintype.card_fin] using hm
  have h := Hetero.join_mix hM (moment (t:=q)) (Single.mark (t:=t))
    (triple_local hq hqa (hqa.trans hab) hcost)
    (Single.actual_local hta (hta.trans hab) hcost1)
  simpa only [Fintype.card_fin,Nat.mul_comm u 3,Nat.mul_one] using h

def tailCost (a b q : ℕ) : ℕ :=
  let t := (q+1)/3
  t+(a-t)*(b-t)

theorem tail_fits {a b q t r : ℕ} (hab : a≤b) (hq : 4≤q) (hqa : q≤a)
    (ht : 3*t=q+1) (hcost : 3*(a*b)≤3*r+q*L a b)
    (hL : 3*t*(t-1)≤L a b) : tailCost a b q≤r := by
  let x := a-t
  let y := b-t
  have hx : t+x=a := Nat.add_sub_of_le (by omega)
  have hy : t+y=b := Nat.add_sub_of_le (by omega)
  have hkey : 3*(t+x*y)+3*t*L a b = 3*(a*b)+3*t*(t-1) := by
    have eq : L a b=2*(t-1)+x+y := by unfold L; omega
    rw [eq,←hx,←hy]
    have e : t=(t-1)+1 := by omega
    generalize t-1=w at *
    rw [e]
    ring
  have eq : 3*t*L a b=q*L a b+L a b := by rw [ht,Nat.add_mul,Nat.one_mul]
  have ht' : (q+1)/3=t := by omega
  unfold tailCost
  rw [ht']
  change t+x*y≤r
  omega

theorem repair_single {a b c r q : ℕ} (hab : a≤b) (h0 : 4≤q) (ha : q≤a)
    (h2 : q%3=2) (h1 : c%3=1) (hcost : 3*(a*b)≤3*r+q*L a b)
    (hm : c*q+1≤3*r) (htail : tailCost a b q≤r) : GridSpan a b c r := by
  let u := c/3
  let t := (q+1)/3
  have hcv : c=3*u+1 := by unfold u; omega
  have ht : 3*t=q+1 := by unfold t; omega
  have hbudget : 3*(u*q+1*t)=c*q+1 := by
    calc
      _ = 3*u*q+3*t := by ring
      _ = _ := by rw [ht,hcv]; ring
  rw [hcv]
  exact one_three hab (by omega : 3≤q) ha (by omega : t≤a) hcost htail (by omega)

def Ready30 (a b c q r : ℕ) : Prop := Ready29 a b c q r ∨ 4*q≤3*a ∨ tailCost a b q≤r
instance (a b c q r : ℕ) : Decidable (Ready30 a b c q r) := by unfold Ready30; infer_instance

theorem all_residues_grid30 {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (h0 : 4≤q) (ha : q≤a) (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hready : Ready30 a b c q r) : GridSpan a b c r := by
  by_cases h : Ready29 a b c q r ∨ 4*q≤3*a
  · exact unpadded30 hab hc h0 ha hcost hm h
  have ht : tailCost a b q≤r := (or_assoc.mpr hready).resolve_left h
  unfold Ready29 at h
  exact repair_single hab h0 ha (by omega) (by omega) hcost (by omega) ht

#print axioms one_three
#print axioms tail_fits
#print axioms repair_single
#print axioms all_residues_grid30
end RectangularH3.ShortPencil.Steiner.Directed
