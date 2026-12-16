import FoldComplete34
import ShearThreeLocal34

/-! In the long official branch, all integer triple quotas are realized
when a≥4. The only remaining obstruction for this particular team of
charts is the arithmetic incompatibility between density and ceiling.
This does not delimit the full extent of other, unrelated H3 witnesses. -/
namespace RectangularH3.ShortPencil.Steiner.Directed

theorem long_any34 {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) :
    GridSpan a b c (expected a b c) := by
  by_cases hs : q≤a ∨ q%3=0
  · exact (long_all32 (by omega) hab hc hr hq hs hcost hm).2
  have hqa : a<q := Nat.lt_of_not_ge (fun f => hs (.inl f))
  obtain ⟨hb,hmax,_⟩ := Shear.long_limits (by omega) hab hc hr hm
  have H := Shear.every_local ha hqa hb hmax hcost
  rw [←hr]
  by_cases hready : Ready29 a b c q r
  · exact Shear.pair_grid hab (by unfold L at hc;omega) (by omega) hmax.le hcost hm hready H
  exact Shear.all_sharp (by omega) hab hc hr hqa hmax hcost hready H

def AllQuota34 (a b c : ℕ) : Prop :=
  let r := expected a b c
  4≤a ∧ a≤b ∧ L a b<c ∧ c+L a b≤a*b ∧
    3*(a*b*c)+(3*r%c)*L a b≤3*(r*(c+L a b))
instance (a b c : ℕ) : Decidable (AllQuota34 a b c) := by unfold AllQuota34;infer_instance

theorem allquota34_iff {a b c r : ℕ} (hr : r=expected a b c) :
    AllQuota34 a b c ↔ 4≤a ∧ a≤b ∧ L a b<c ∧ c+L a b≤a*b ∧
      ∃ q, 3≤q ∧ 3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r := by
  subst r
  let r := expected a b c
  constructor
  · rintro ⟨ha,hab,hc,hu,h⟩
    have hc0 : 0<c := by omega
    have he : a+b+c-2=c+L a b := by unfold L;omega
    have ceil : a*b*c≤r*(c+L a b) := by
      rw [Nat.mul_comm r,←he]
      exact (ceilDiv_le_iff_le_mul (by omega : 0<a+b+c-2)).mp le_rfl
    refine ⟨ha,hab,hc,hu,3*r/c,LongGateArithmetic32.three_le_floor hc0 hu ceil,
      (LongGateArithmetic32.quotient_iff hc0).mpr h,?_⟩
    have := Nat.mod_add_div (3*r) c
    omega
  rintro ⟨ha,hab,hc,hu,q,_,hcost,hm⟩
  have hc0 : 0<c := by omega
  have hq : q≤3*r/c := (Nat.le_div_iff_mul_le hc0).mpr (by rwa [Nat.mul_comm])
  exact ⟨ha,hab,hc,hu,(LongGateArithmetic32.quotient_iff hc0).mp
    (hcost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (L a b) hq) _))⟩

theorem allquota34_grid {a b c : ℕ} (h : AllQuota34 a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨ha,hab,hc,_,_,hq,hco,hm⟩ := (allquota34_iff rfl).mp h
  exact long_any34 ha hab hc rfl hq hco hm

def CertifiedAll34 (a b c : ℕ) := CertifiedFold34 a b c ∨ AllQuota34 a b c
instance (a b c : ℕ) : Decidable (CertifiedAll34 a b c) := by unfold CertifiedAll34;infer_instance

theorem certifiedAll_grid {a b c : ℕ} (h : CertifiedAll34 a b c) :
    GridSpan a b c (expected a b c) := Or.elim h certifiedFold_grid allquota34_grid

#print axioms long_any34
#print axioms allquota34_iff
#print axioms allquota34_grid
#print axioms certifiedAll_grid
end RectangularH3.ShortPencil.Steiner.Directed
