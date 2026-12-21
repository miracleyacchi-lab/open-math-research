import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace RectangularH3.V21Windows

open scoped BigOperators

def forbidBound (C D Δ : ℤ) : ℤ := max 0 ((C+D-1)/D+Δ)

theorem forbidBound_scaled2320 {C D Δ : ℤ} (hc : 0≤C) (hd : 0<D) (hh : -1≤Δ) :
    D * forbidBound C D Δ ≤ C + D + D*Δ := by
  have hi := Int.ediv_mul_le (C+D-1) (ne_of_gt hd)
  have hg : 0 ≤ D * (1+Δ) :=
    mul_nonneg (le_of_lt hd) (by omega)
  unfold forbidBound
  by_cases hm : 0 ≤ (C+D-1)/D+Δ
  · rw [max_eq_right hm, mul_add, mul_comm D ((C+D-1)/D)]
    omega
  · rw [max_eq_left (by omega), mul_zero]
    rw [mul_add, mul_one] at hg
    omega

/-- V20/V21 fifth predicate: drift cancels in the sum. Shifted residues
must be injective on the actual candidate list; counts from incompatible
parameter lists cannot be added to get a witness. -/
theorem some_legal_shift2320 {a D : ℕ} (hD : 0<D)
    (C Δ : Fin a → ℤ) (φ : Fin a → Fin D → ℤ)
    (hc : ∀ i, 0≤C i) (hΔ : ∀ i, -1≤Δ i) (hcancel : ∑ i, Δ i = 0)
    (hinj : ∀ i, Function.Injective (φ i))
    (hbudget : (a:ℤ)*D + ∑ i, C i < (D:ℤ)*D) :
    ∃ ell : Fin D, ∀ i, ¬ (1 ≤ φ i ell ∧ φ i ell ≤ (C i+D-1)/D+Δ i) := by
  classical
  let bad (i : Fin a) : Finset (Fin D) :=
    Finset.univ.filter (fun ell => 1 ≤ φ i ell ∧ φ i ell ≤ (C i+D-1)/D+Δ i)
  have hcard (i : Fin a) : ((bad i).card : ℤ) ≤ forbidBound (C i) D (Δ i) := by
    have hh : (bad i).card ≤ (Finset.Icc (1:ℤ) ((C i+D-1)/D+Δ i)).card := by
      apply Finset.card_le_card_of_injOn (φ i)
      · intro j hj
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
      · exact (hinj i).injOn
    rw [Int.card_Icc] at hh
    by_cases hz : 0≤(C i+D-1)/D+Δ i
    · have hp := Int.toNat_of_nonneg hz
      have hnat : ((C i + D - 1)/D+Δ i+1-1).toNat = ((C i+D-1)/D+Δ i).toNat := by
        congr 1
        omega
      rw [hnat] at hh
      have hcast : ((bad i).card : ℤ) ≤ (((C i+D-1)/D+Δ i).toNat : ℤ) := by exact_mod_cast hh
      rw [hp] at hcast
      simpa only [forbidBound, max_eq_right hz] using hcast
    · have hh' : ((C i+D-1)/D+Δ i+1-1).toNat=0 := by omega
      rw [hh'] at hh
      have he : (bad i).card=0 := by omega
      simp [he, forbidBound, max_eq_left (show (C i+D-1)/D+Δ i ≤ 0 by omega)]
  have hloc (i : Fin a) :
     (D:ℤ) * (bad i).card ≤ C i + D + D * Δ i :=
    (mul_le_mul_of_nonneg_left (hcard i) (by omega)).trans
      (forbidBound_scaled2320 (hc i) (by omega) (hΔ i))
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin a))) => hloc i)
  have hscaled : (D:ℤ) * (∑ i, ((bad i).card : ℤ)) < (D:ℤ)*D := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcancel, mul_zero, add_zero,
       Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    exact htot.trans_lt (by linarith)
  have hsum : (∑ i, (bad i).card) < D := by
    by_contra! hh
    have hz : (D:ℤ) ≤ ∑ i, ((bad i).card : ℤ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hh
    exact (not_le_of_gt hscaled) (mul_le_mul_of_nonneg_left hz (by omega))
  by_contra! hnone
  have hsub : Finset.univ ⊆ Finset.univ.biUnion bad := by
    intro t _
    obtain ⟨i,hi⟩ := hnone t
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hub : D ≤ ∑ i, (bad i).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact (not_le_of_gt hsum) hub

#print axioms forbidBound_scaled2320
#print axioms some_legal_shift2320

end RectangularH3.V21Windows
