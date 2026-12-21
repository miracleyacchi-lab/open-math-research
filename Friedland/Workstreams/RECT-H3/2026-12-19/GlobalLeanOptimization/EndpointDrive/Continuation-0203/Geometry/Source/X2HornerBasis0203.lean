import X2HornerRoot0203
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! Actual coefficient functionals at the original basic slopes:
the finite polynomial columns (not extra evaluation labels) form
a basis on distinct basic nodes. -/
namespace RectangularH3.X2

open Polynomial
open scoped BigOperators

theorem actual_horner_basis_independent_0203 {k B : Type*} [Field k] [Fintype B]
    (d : ℕ → k) (s : B → k) (hs : Function.Injective s) :
    LinearIndependent k (fun n : Fin (Fintype.card B) =>
      (fun j : B => basicHorner0203 d (Fintype.card B) n (s j))) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S c hzero a ha
  by_contra hca
  let T := S.filter (fun i => c i ≠ 0)
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨ha,hca⟩
  let m := T.max' ⟨a,haT⟩
  have hm := T.max'_mem ⟨a,haT⟩
  let F : k[X] := ∑ i ∈ S, c i • hornerPoly0203 d i
  have hd : F.degree < (Finset.univ : Finset B).card := by
    have hle : F.natDegree ≤ Fintype.card B - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_smul_le _ _).trans (by
        rw [(horner_poly_monic_degree_0203 d i).2]
        exact Nat.le_pred_of_lt i.isLt)
    rw [Finset.card_univ]
    exact (degree_le_natDegree.trans_lt (by
      exact_mod_cast hle.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt a.isLt) (by decide : 0<1))))
  have hval : ∀ j ∈ (Finset.univ : Finset B), F.eval (s j) = 0 := by
    intro j hj
    have h := congrFun hzero j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
    simpa only [F, eval_finsetSum, eval_smul, horner_poly_eval_0203,
      basicHorner0203, Fin.isLt, if_true] using h
  have hF := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    (Finset.univ : Finset B) hs.injOn hd hval
  have hcoeff := congrArg (fun P : k[X] => P.coeff m) hF
  have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm).2
  simp only [F, finsetSum_coeff, coeff_smul, coeff_zero] at hcoeff
  have hother : ∀ i ∈ S, i ≠ m → c i • (hornerPoly0203 d i).coeff m = 0 := by
    intro i hi hne
    by_cases hz : c i = 0
    · simp [hz]
    · have hle : i ≤ m := Finset.le_max' T i (Finset.mem_filter.mpr ⟨hi,hz⟩)
      have hlt : (i : ℕ) < (m : ℕ) := lt_of_le_of_ne hle (fun he => hne (Fin.ext he))
      rw [coeff_eq_zero_of_natDegree_lt (by
        rw [(horner_poly_monic_degree_0203 d i).2]
        exact hlt),smul_zero]
  rw [Finset.sum_eq_single m hother (fun h => (h hmS).elim)] at hcoeff
  have h1 := (horner_poly_monic_degree_0203 d m).1.coeff_natDegree
  rw [(horner_poly_monic_degree_0203 d m).2] at h1
  rw [h1,smul_eq_mul,mul_one] at hcoeff
  exact hcm hcoeff

theorem actual_horner_extractors_0203 {k B : Type*} [Field k] [Fintype B]
    (d : ℕ → k) (s : B → k) (hs : Function.Injective s) :
    ∃ C : Fin (Fintype.card B) → (B → k) →ₗ[k] k,
      ∀ a n, C a (fun j => basicHorner0203 d (Fintype.card B) n (s j)) =
        if n = (a : ℕ) then 1 else 0 := by
  classical
  let b := fun n : Fin (Fintype.card B) =>
    (fun j : B => basicHorner0203 d (Fintype.card B) n (s j))
  have hl : LinearIndependent k b := actual_horner_basis_independent_0203 d s hs
  obtain ⟨R,hR⟩ := (Finsupp.linearCombination k b).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hl)
  refine ⟨fun a => (Finsupp.lapply a).comp R, ?_⟩
  intro a n
  by_cases hn : n < Fintype.card B
  · let i : Fin (Fintype.card B) := ⟨n,hn⟩
    have hRi : R (b i) = Finsupp.single i 1 := by
      simpa using LinearMap.congr_fun hR (Finsupp.single i (1:k))
    change R (b i) a = _
    rw [hRi, Finsupp.single_apply]
    by_cases h : n = (a : ℕ)
    · have he : i = a := Fin.ext h
      simp [he,h]
    · have he : i ≠ a := fun he => h (congrArg Fin.val he)
      simp [he,h]
  · have hne : n ≠ (a : ℕ) := fun he => hn (he ▸ a.isLt)
    simp only [basicHorner0203, hn, if_false, hne]
    exact map_zero _

#print axioms actual_horner_extractors_0203
end RectangularH3.X2
