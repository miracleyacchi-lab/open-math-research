import ElevenScalarTransverse

namespace RectangularH3.ElevenCore
open Polynomial
open scoped BigOperators

noncomputable def scalarLagrange (z : Fin 13 → ℂ)
    (S : Finset (Fin 13)) (j : Fin 13) : Polynomial ℂ :=
  C ((rootFactor (S.erase j) z).eval (z j))⁻¹ *
    rootFactor (S.erase j) z

theorem scalarLagrange_eval (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (S : Finset (Fin 13)) (i j : Fin 13) (hi : i ∈ S) :
    (scalarLagrange z S j).eval (z i) = if i = j then 1 else 0 := by
  classical
  simp only [scalarLagrange, eval_mul, eval_C]
  split_ifs with h
  · subst i
    apply inv_mul_cancel₀
    intro he
    have hm := (rootFactor_zero_iff _ z hz j).mp he
    exact (Finset.notMem_erase j S) hm
  · rw [(rootFactor_zero_iff _ z hz i).mpr (Finset.mem_erase.mpr ⟨h,hi⟩), mul_zero]

theorem scalarLagrange_degree (z : Fin 13 → ℂ)
    (S : Finset (Fin 13)) (j : Fin 13) :
    (scalarLagrange z S j).natDegree ≤ S.card := by
  unfold scalarLagrange
  calc
    _ ≤ (C ((rootFactor (S.erase j) z).eval (z j))⁻¹).natDegree +
      (rootFactor (S.erase j) z).natDegree := natDegree_mul_le
    _ ≤ S.card := by
      simp only [natDegree_C, zero_add]
      exact (rootFactor_degree_le _ _).trans (Finset.card_le_card (Finset.erase_subset _ _))

theorem scalar_partial_interpolation (z : Fin 13 → ℂ)
    (hz : Function.Injective z) (S : Finset (Fin 13))
    (n : ℕ) (hs : S.card < n) (c : Fin 13 → ℂ) :
    ∃ u : Fin n → ℂ, ∀ i ∈ S, (∑ d, u d * z i ^ d.val) = c i := by
  classical
  let p : Polynomial ℂ := ∑ j ∈ S, C (c j) * scalarLagrange z S j
  have hp : p.natDegree ≤ S.card := by
    unfold p
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    calc
      _ ≤ (C (c j)).natDegree + (scalarLagrange z S j).natDegree := natDegree_mul_le
      _ ≤ S.card := by simpa using scalarLagrange_degree z S j
  refine ⟨fun d => p.coeff d.val, ?_⟩
  intro i hi
  rw [bounded_coeff_eval n p (lt_of_le_of_lt hp hs)]
  simp [p, Polynomial.eval_sum, scalarLagrange_eval z hz S _ _ hi, Finset.sum_ite_eq', hi]

theorem scalar_transverse_of_partition
    (z : Fin 13 → ℂ) (hz : Function.Injective z)
    (x : Fin 9 → ℂ) (y : Fin 6 → ℂ) (I : Finset (Fin 13))
    (hI : I.card = 8)
    (hx : ∀ j ∈ I, (∑ i, x i * z j ^ i.val) = 0)
    (hy : ∀ j ∉ I, (∑ i, y i * z j ^ i.val) = 0)
    (hyn : ∀ j ∈ I, (∑ i, y i * z j ^ i.val) ≠ 0)
    (hxn : ∀ j ∉ I, (∑ i, x i * z j ^ i.val) ≠ 0) :
    Function.Surjective (fun d : (Fin 9 → ℂ) × (Fin 6 → ℂ) =>
      scalarEvaluation z (scalarProduct d.1 y + scalarProduct x d.2)) := by
  apply scalar_transverse z x y I hx hy hyn hxn
  · intro c
    exact scalar_partial_interpolation z hz I 9 (by omega) c
  · intro c
    have hc : Iᶜ.card = 5 := by
      rw [Finset.card_compl, hI]
      decide
    obtain ⟨v,hv⟩ := scalar_partial_interpolation z hz Iᶜ 6 (by omega) c
    exact ⟨v,fun j hj => hv j (Finset.mem_compl.mpr hj)⟩

#print axioms scalar_transverse_of_partition
end RectangularH3.ElevenCore
