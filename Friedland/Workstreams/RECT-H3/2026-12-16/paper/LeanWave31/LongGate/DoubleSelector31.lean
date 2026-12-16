import SteinerUnpadded27
import DoubleMix31
import FourSelector30

namespace RectangularH3.ShortPencil.Steiner.Directed

/-- The long-side test has *no* residue/repair check. -/
def Long31 (a b c r : ℕ) : Prop :=
  a≤b ∧ L a b<c ∧ 3≤cap a c r ∧ 3*(a*b)≤3*r+cap a c r*L a b

instance (a b c r : ℕ) : Decidable (Long31 a b c r) := by unfold Long31; infer_instance

theorem long_iff31 {a b c r : ℕ} :
    Long31 a b c r ↔ a≤b ∧ L a b<c ∧ ∃ q, 3≤q ∧ q≤a ∧
      3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r := by
  constructor
  · rintro ⟨hab,hc,hcap,hco⟩
    refine ⟨hab,hc,cap a c r,hcap,min_le_left _ _,hco,?_⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp (min_le_right _ _)
  · rintro ⟨hab,hc,q,hq,hqa,hco,hm⟩
    have hcap : q≤cap a c r := by
      apply le_min hqa
      exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    exact ⟨hab,hc,hq.trans hcap,hco.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _)⟩

theorem long_all31 {a b c r q : ℕ} (hab : a≤b)
    (hc : L a b<c) (hr : r=expected a b c) (hq : 3≤q) (hqa : q≤a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) : GridSpan a b c r := by
  by_cases h : 4≤q
  · exact long_grid31 hab hc hr h hqa hcost hm
  have eq : q=3 := by omega
  subst q
  have he : 1+(a-1)*(b-1)≤r := by
    have ht : (a-1)*(b-1)+a+b=a*b+1 := by
      have ha : a=(a-1)+1 := by omega
      have hb : b=(b-1)+1 := by omega
      generalize a-1=x at *
      generalize b-1=y at *
      rw [ha,hb]
      ring
    unfold L at hcost
    omega
  have hM : 0*3+c*1≤r := by omega
  simpa only [Nat.mul_zero,Nat.zero_add] using one_three hab hq hqa (by omega : 1≤a) hcost he hM

def Certified31 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Certified30 a b c ∨ Long31 a b c r ∨ Mixed31 a b c r ∨ Mixed31 a c b r ∨ Mixed31 b c a r

instance (a b c : ℕ) : Decidable (Certified31 a b c) := by unfold Certified31;infer_instance

theorem certified_grid31 {a b c : ℕ} (h : Certified31 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h|h
  · exact certified_grid30 h
  · obtain ⟨hab,hc,q,hq,hqa,hcost,hm⟩ := long_iff31.mp h
    exact long_all31 hab hc rfl hq hqa hcost hm
  · exact mixed_grid31 h
  · exact Boundary.Matching.swap_last (mixed_grid31 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (mixed_grid31 h))

theorem certified31_of_certified30 {a b c : ℕ} (h : Certified30 a b c) : Certified31 a b c :=
  .inl h

theorem aligned31 {a b c q : ℕ} (hab : a≤b) (hc : L a b<c) (hq : 3≤q) (hqa : q≤a)
    (he : 3*(a*b)=q*(L a b+c)) :
    Certified31 a b c ∧ GridSpan a b c (expected a b c) := by
  have hm := (expected_between_thirds (by omega : 2<a+b) he).1
  have hcost : 3*(a*b)≤3*expected a b c+q*L a b := by
    rw [Nat.mul_add,Nat.mul_comm q c] at he
    omega
  have H : Certified31 a b c := .inr (.inl (long_iff31.mpr ⟨hab,hc,q,hq,hqa,hcost,hm⟩))
  exact ⟨H,certified_grid31 H⟩

#print axioms long_iff31
#print axioms long_all31
#print axioms certified_grid31
#print axioms aligned31
end RectangularH3.ShortPencil.Steiner.Directed
