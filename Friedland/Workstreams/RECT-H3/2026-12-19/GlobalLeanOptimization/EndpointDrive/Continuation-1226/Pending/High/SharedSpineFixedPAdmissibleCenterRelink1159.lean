import SharedSpineFixedPSpectrumLight1159
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.SharedSpine
open Matrix
variable {K V D I : Type*} [Field K] [CharZero K] [Fintype V] [DecidableEq V]
    [Fintype D] [Fintype I] [DecidableEq I]

/-- Test directness of the projected entire annihilators, not only of a chosen subfamily.
The first output is the tuple of literal dual pencil equations; the last output
is the sum of their core restrictions. -/
def fixedPDirectnessMatrix {K : Type*} [CommRing K] (P : Matrix D V K) (lam : I → K) (A : Matrix V V K) :
    Matrix ((I × V) ⊕ V) (I × (V ⊕ D)) K :=
  Matrix.of fun r c => match r, c with
  | .inl (i,j), (i', .inl k) => if i = i' then (A - lam i • (1 : Matrix V V K)) k j else 0
  | .inl (i,j), (i', .inr k) => if i = i' then P k j else 0
  | .inr j, (_, .inl k) => if k = j then 1 else 0
  | .inr _, (_, .inr _) => 0

def fixedPBatchPencil {K : Type*} [CommRing K] (P : Matrix D V K) (l : K) (A : Matrix V V K) :
    Matrix (V ⊕ D) V K :=
  Matrix.of fun i j => i.elim (fun k => (A-l • (1 : Matrix V V K)) k j) (fun k => P k j)

omit [Fintype V] [Fintype D] in
theorem fixedPBatchPencil_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Matrix D V R) (l : R) (A : Matrix V V R) :
    (fixedPBatchPencil P l A).map f = fixedPBatchPencil (P.map f) (f l) (A.map f) := by
  ext r j
  rcases r with k | k
  · by_cases hk : k = j <;> simp [fixedPBatchPencil, Matrix.map_apply, Matrix.one_apply, hk]
  · rfl

omit [Fintype V] [Fintype D] [Fintype I] in
theorem fixedPDirectnessMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : Matrix D V R) (l : I → R) (A : Matrix V V R) :
    (fixedPDirectnessMatrix P l A).map f = fixedPDirectnessMatrix (P.map f) (f ∘ l) (A.map f) := by
  ext r c
  rcases c with ⟨i', k | k⟩ <;> rcases r with ⟨i,j⟩ | j
  · by_cases hi : i = i' <;> by_cases hk : k = j <;>
      simp [fixedPDirectnessMatrix, Matrix.map_apply, Matrix.one_apply, hi, hk]
  · by_cases hk : k = j <;> simp [fixedPDirectnessMatrix, Matrix.map_apply, hk]
  · by_cases hi : i = i' <;> simp [fixedPDirectnessMatrix, Matrix.map_apply, hi]
  · simp [fixedPDirectnessMatrix, Matrix.map_apply]

omit [CharZero K] in
theorem fixedP_guard_of_literal_injective {r c σ : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (M : Matrix r c (MvPolynomial σ K)) (u : σ → K)
    (hu : Function.Injective (M.map (MvPolynomial.eval u)).mulVec) :
    ∃ g : MvPolynomial σ K, MvPolynomial.eval u g ≠ 0 ∧
      ∀ x, MvPolynomial.eval x g ≠ 0 →
        Function.Injective (M.map (MvPolynomial.eval x)).mulVec := by
  classical
  let N := M.map (MvPolynomial.eval u)
  obtain ⟨L, hL⟩ := N.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective N.toLin' from hu))
  have hLN : L.toMatrix' * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  let LC := L.toMatrix'.map (MvPolynomial.C : K →+* MvPolynomial σ K)
  let g := (LC * M).det
  have he (x : σ → K) :
      MvPolynomial.eval x g = (L.toMatrix' * M.map (MvPolynomial.eval x)).det := by
    rw [show MvPolynomial.eval x g = ((LC * M).map (MvPolynomial.eval x)).det from
      (MvPolynomial.eval x).map_det _]
    rw [Matrix.map_mul]
    have hc : LC.map (MvPolynomial.eval x) = L.toMatrix' := by
      ext i j
      change MvPolynomial.eval x (MvPolynomial.C (L.toMatrix' i j)) = _
      simp
    rw [hc]
  refine ⟨g, by rw [he, hLN, Matrix.det_one]; exact one_ne_zero, ?_⟩
  intro x h a b hab
  rw [he] at h
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab]

/-- A single actual new row has the same fixed P, all full-domain pencil
ranks, joint directness of the projected kernels, and genuine simple spectrum
relative to the first row B. The input center needs no spectrum property. -/
theorem fixedP_admissible_center (P : Matrix D V K) (lam : I → K)
    (B A₀ : Matrix V V K)
    (hRank : ∀ i, Function.Injective (fixedPBatchPencil P (lam i) A₀).mulVec)
    (hDirect : Function.Injective (fixedPDirectnessMatrix P lam A₀).mulVec) :
    ∃ A : Matrix V V K,
      (∀ i, Function.Injective (fixedPBatchPencil P (lam i) A).mulVec) ∧
      Function.Injective (fixedPDirectnessMatrix P lam A).mulVec ∧ (A-B).charpoly.Separable := by
  classical
  let C : K →+* MvPolynomial (V × V) K := MvPolynomial.C
  let U : Matrix V V (MvPolynomial (V × V) K) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let N i := fixedPBatchPencil (P.map C) (C (lam i)) U
  let J := fixedPDirectnessMatrix (P.map C) (C ∘ lam) U
  have hN (A : Matrix V V K) (i : I) :
      (N i).map (MvPolynomial.eval fun ij => A ij.1 ij.2) = fixedPBatchPencil P (lam i) A := by
    let ev := MvPolynomial.eval fun ij : V × V => A ij.1 ij.2
    have hp : (P.map C).map ev = P := by ext i j; exact MvPolynomial.eval_C _
    have hU : U.map ev = A := by ext i j; exact MvPolynomial.eval_X _
    change (fixedPBatchPencil (P.map C) (C (lam i)) U).map ev = _
    rw [fixedPBatchPencil_map, hp, hU]
    congr 1
    exact MvPolynomial.eval_C _
  have hJ (A : Matrix V V K) :
      J.map (MvPolynomial.eval fun ij => A ij.1 ij.2) = fixedPDirectnessMatrix P lam A := by
    let ev := MvPolynomial.eval fun ij : V × V => A ij.1 ij.2
    have hp : (P.map C).map ev = P := by ext i j; exact MvPolynomial.eval_C _
    have hU : U.map ev = A := by ext i j; exact MvPolynomial.eval_X _
    change (fixedPDirectnessMatrix (P.map C) (C ∘ lam) U).map ev = _
    rw [fixedPDirectnessMatrix_map, hp, hU]
    congr 1
    funext i
    exact MvPolynomial.eval_C _
  obtain ⟨g, hg₀, hg⟩ := fixedP_guard_of_literal_injective J (fun ij => A₀ ij.1 ij.2)
    (by rw [hJ]; exact hDirect)
  choose p hp₀ hp using fun i => fixedP_guard_of_literal_injective (N i) (fun ij => A₀ ij.1 ij.2)
    (by rw [hN]; exact hRank i)
  let G := g * ∏ i, p i
  have hG : G ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun ij : V × V => A₀ ij.1 ij.2)) h0
    simp only [G, map_mul, map_prod, map_zero] at he
    exact (mul_ne_zero hg₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hp₀ i))) he
  obtain ⟨A, hA, hs⟩ := fixedP_simultaneous_simple_spectrum_light1159 B G hG
  simp only [G, map_mul, map_prod] at hA
  refine ⟨A, ?_, ?_, hs⟩
  · intro i
    rw [← hN A i]
    exact hp i _ ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hA)) i (Finset.mem_univ i))
  · rw [← hJ A]
    exact hg _ (left_ne_zero_of_mul hA)

#print axioms fixedP_admissible_center
end RectangularH3.SharedSpine


namespace RectangularH3.SharedSpine
open Matrix
variable {K V D I : Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [Fintype I] [DecidableEq I]

theorem fixedPDirectnessMatrix_own (P : Matrix D V K) (lam : I → K)
    (A : Matrix V V K) (q : I × (V ⊕ D) → K) (i : I) (j : V) :
    (fixedPDirectnessMatrix P lam A *ᵥ q) (.inl (i,j)) =
      ((fixedPBatchPencil P (lam i) A)ᵀ *ᵥ fun u => q (i,u)) j := by
  classical
  simp [fixedPDirectnessMatrix, fixedPBatchPencil, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_sum_type, ite_mul, Finset.sum_add_distrib]

theorem fixedPDirectnessMatrix_restrict (P : Matrix D V K) (lam : I → K)
    (A : Matrix V V K) (q : I × (V ⊕ D) → K) (j : V) :
    (fixedPDirectnessMatrix P lam A *ᵥ q) (.inr j) = ∑ i, q (i,.inl j) := by
  classical
  simp [fixedPDirectnessMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_sum_type, ite_mul, Finset.sum_ite_eq']

theorem fixedPDirectnessMatrix_injective_iff (P : Matrix D V K) (lam : I → K)
    (A : Matrix V V K) :
    Function.Injective (fixedPDirectnessMatrix P lam A).mulVec ↔
      ∀ n : I → (V ⊕ D) → K,
        (∀ i, (fixedPBatchPencil P (lam i) A)ᵀ *ᵥ n i = 0) →
        (∀ j, ∑ i, n i (.inl j) = 0) → n = 0 := by
  classical
  constructor
  · intro h n hp hs
    let q : I × (V ⊕ D) → K := fun p => n p.1 p.2
    have hq : fixedPDirectnessMatrix P lam A *ᵥ q = 0 := by
      funext r
      rcases r with ⟨i,j⟩ | j
      · exact (fixedPDirectnessMatrix_own P lam A q i j).trans (congrFun (hp i) j)
      · exact (fixedPDirectnessMatrix_restrict P lam A q j).trans (hs j)
    have he : q = 0 := h (by rw [hq, Matrix.mulVec_zero])
    funext i u
    exact congrFun he (i,u)
  · intro h
    change Function.Injective (fixedPDirectnessMatrix P lam A).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    change fixedPDirectnessMatrix P lam A *ᵥ q = 0 at hq
    have hn := h (fun i u => q (i,u)) (fun i => by
      funext j
      rw [← fixedPDirectnessMatrix_own P lam A q i j, hq]
      rfl) (fun j => by
      rw [← fixedPDirectnessMatrix_restrict P lam A q j, hq]
      rfl)
    funext ⟨i,u⟩
    exact congrFun (congrFun hn i) u

#print axioms fixedPDirectnessMatrix_injective_iff
end RectangularH3.SharedSpine
