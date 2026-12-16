import MixedMinArith26
import Mathlib.Algebra.Order.Floor.Div

namespace RectangularH3.ShortPencil.Steiner
open scoped Nat

def minPairOwners (E L : ℕ) := max 3 ((2*E) ⌈/⌉ L)
def minTripleOwners (E L : ℕ) := firstHead ((3*E) ⌈/⌉ L)

theorem minPairOwners_valid {E L : ℕ} (hL : 0<L) :
    3≤minPairOwners E L ∧ 2*E≤minPairOwners E L*L := by
  refine ⟨le_max_left _ _,?_⟩
  rw [Nat.mul_comm (minPairOwners E L) L]
  exact (ceilDiv_le_iff_le_mul hL).mp (le_max_right _ _)

theorem minTripleOwners_valid {E L : ℕ} (hL : 0<L) :
    AdmissibleHead (minTripleOwners E L) ∧ 3*E≤minTripleOwners E L*L := by
  refine ⟨first_head_admissible _,?_⟩
  rw [Nat.mul_comm (minTripleOwners E L) L]
  exact (ceilDiv_le_iff_le_mul hL).mp (first_head_ge _)

theorem minPairOwners_le {E L p : ℕ} (hL : 0<L) (h₃ : 3≤p) (h : 2*E≤p*L) :
    minPairOwners E L≤p := by
  apply max_le h₃
  rw [ceilDiv_le_iff_le_mul hL,Nat.mul_comm L]
  exact h

theorem minTripleOwners_le {E L q : ℕ} (hL : 0<L) (hq : AdmissibleHead q) (h : 3*E≤q*L) :
    minTripleOwners E L≤q := by
  apply first_head_le _ hq
  rw [ceilDiv_le_iff_le_mul hL,Nat.mul_comm L]
  exact h

def OptimizedMixBudget (E L a c r : ℕ) : Prop :=
  let p := minPairOwners E L
  let q := minTripleOwners E L
  let w := cheapMix c p q
  c≠1 ∧ p≤a ∧ q≤a ∧ w.1*p+w.2*q≤r

instance (E L a c r : ℕ) : Decidable (OptimizedMixBudget E L a c r) := by
  unfold OptimizedMixBudget
  infer_instance

/-- Test all available triples and pairs with a constant number of
integer operations and the sign of the exchange cost. -/
theorem optimized_mix_budget_iff {E L a c r : ℕ} (hL : 0<L) :
    OptimizedMixBudget E L a c r ↔ ∃ u v p q,
      c=2*u+3*v ∧ 3≤p ∧ p≤a ∧ AdmissibleHead q ∧ q≤a ∧
      u*p+v*q≤r ∧ 2*E≤p*L ∧ 3*E≤q*L := by
  constructor
  · rintro ⟨hc,hpa,hqa,hs⟩
    obtain ⟨u,v,he,h'⟩ := cheapMix_iff.mp ⟨hc,hs⟩
    obtain ⟨hp1,hp2⟩ := minPairOwners_valid (E:=E) hL
    obtain ⟨hq1,hq2⟩ := minTripleOwners_valid (E:=E) hL
    exact ⟨u,v,_,_,he,hp1,hpa,hq1,hqa,h',hp2,hq2⟩
  · rintro ⟨u,v,p,q,he,hp1,hpa,hq1,hqa,hmark,hp2,hq2⟩
    have hp := minPairOwners_le hL hp1 hp2
    have hq := minTripleOwners_le hL hq1 hq2
    have h' : u*minPairOwners E L+v*minTripleOwners E L≤r :=
      (Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)).trans hmark
    obtain ⟨hc,hbest⟩ := cheapMix_iff.mpr ⟨u,v,he,h'⟩
    exact ⟨hc,hp.trans hpa,hq.trans hqa,hbest⟩

#print axioms optimized_mix_budget_iff
end RectangularH3.ShortPencil.Steiner
