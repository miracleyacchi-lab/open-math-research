import Mathlib

/-! Staged abstract lemma only; not in the active verification root.
The two pivot solves must be connected to actual crossMatrix factors. -/
namespace ResearchVerification.Friedland.SquareH2.CrossCommutatorDraft

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem cross_zero_of_commutator (P Q : V →ₗ[K] V)
    (hcomm : ∀ d : V, P (Q d) = Q (P d) → d = 0)
    (u00 u01 u10 u11 : V)
    (hy0 : u00 = -P u10) (hy1 : u01 = -P u11)
    (hz0 : u00 = -Q u01) (hz1 : u10 = -Q u11) :
    u00 = 0 ∧ u01 = 0 ∧ u10 = 0 ∧ u11 = 0 := by
  have h : P (Q u11) = Q (P u11) := by
    calc
      P (Q u11) = -P u10 := by rw [hz1, map_neg, neg_neg]
      _ = u00 := hy0.symm
      _ = -Q u01 := hz0
      _ = Q (P u11) := by rw [hy1, map_neg, neg_neg]
  have hd := hcomm u11 h
  have hb : u01 = 0 := by simpa [hd] using hy1
  have hc : u10 = 0 := by simpa [hd] using hz1
  have ha : u00 = 0 := by simpa [hc] using hy0
  exact ⟨ha, hb, hc, hd⟩

#print axioms cross_zero_of_commutator

end ResearchVerification.Friedland.SquareH2.CrossCommutatorDraft
