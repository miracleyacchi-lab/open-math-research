import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Coefficient layer of MARKED §2: one literal quotient on the
full pair space, shared by every selected marked domain. -/
namespace RectangularH3.PaperRecord55
open scoped BigOperators Matrix
variable {F I J W R : Type*} [CommSemiring F]
variable [Fintype I] [Fintype J] [Fintype W] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq W]

def pairing (U : Matrix W (I × J) F) (T : Matrix (I × J) W F) : F :=
  ∑ i, ∑ c, U i c * T c i

def postUnit (Q : Matrix W (I × J) F) (i j : W) : Matrix W (I × J) F :=
  fun k c => if k = j then Q i c else 0

def preUnit (Q : Matrix W (I × J) F) (c d : I × J) : Matrix W (I × J) F :=
  fun i p => if p = d then Q i c else 0

omit [DecidableEq I] [DecidableEq J] in
theorem post_annihilation {Q : Matrix W (I × J) F} {T : Matrix (I × J) W F}
    (h : ∀ i j, pairing (postUnit Q i j) T = 0) : Q * T = 0 := by
  ext i j
  change (Q * T) i j = 0
  calc
    (Q * T) i j = pairing (postUnit Q i j) T := by
      unfold pairing
      rw [Finset.sum_eq_single j]
      · simp [postUnit, Matrix.mul_apply]
      · intro k _ hk
        simp [postUnit, hk]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    _ = 0 := h i j

omit [DecidableEq W] in
theorem private_pairing {Q : Matrix W (I × J) F} {T : Matrix (I × J) W F}
    {c d : I × J} (h : pairing (preUnit Q c d) T = 0) :
    ∑ i, Q i c * T d i = 0 := by
  convert h using 1
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single d]
  · simp [preUnit]
  · intro k _ hk
    simp [preUnit, hk]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

def product (x : R → I → F) (y : R → J → F) (r : R) (c : I × J) : F :=
  x r c.1 * y r c.2

omit [DecidableEq I] [DecidableEq J] in
theorem expand_kernel_products (x : R → I → F) (y : R → J → F)
    {Q : Matrix W (I × J) F} {T : Matrix (I × J) W F}
    (hk : Submodule.span F (Set.range (product x y)) = LinearMap.ker Q.mulVecLin)
    (h : ∀ i j, pairing (postUnit Q i j) T = 0) :
    ∃ β : R → W → F, ∀ c j, T c j = ∑ r, β r j * product x y r c := by
  classical
  have hm := post_annihilation h
  have hs (j : W) : ∃ u : R → F, ∑ r, u r • product x y r = fun c => T c j := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [hk]
    change Q.mulVecLin (fun c => T c j) = 0
    funext i
    change (Q * T) i j = 0
    simp [hm]
  choose f hf using hs
  refine ⟨fun r j => f j r, ?_⟩
  intro c j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (congrFun (hf j) c).symm

omit [Fintype I] [Fintype J] [Fintype W] [DecidableEq W] in
/-- If all unmarked coefficients vanish, the fixed diagonal terms do not
contribute on the record domain. No independence of marked domains enters. -/
theorem kill_fixed_diagonals (x : R → I → F) (y : R → J → F)
    (on : I × J → Prop) (marked : R → Prop) (row : R → I) (col : R → J)
    {T : Matrix (I × J) W F} {β : R → W → F}
    (hx : ∀ r, marked r → ∀ i, x r i = if i = row r then 1 else 0)
    (hy : ∀ r, marked r → ∀ j, y r j = if j = col r then 1 else 0)
    (hdiag : ∀ r, marked r → ¬ on (row r, col r))
    (hsupp : ∀ c, ¬ on c → ∀ j, T c j = 0)
    (hT : ∀ c j, T c j = ∑ r, β r j * product x y r c)
    (hβ : ∀ r, ¬ marked r → ∀ j, β r j = 0) : T = 0 := by
  classical
  ext c j
  change T c j = 0
  by_cases h : on c
  · rw [hT]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hm : marked r
    · unfold product
      rw [hx r hm, hy r hm]
      by_cases hi : c.1 = row r
      · have hj : c.2 ≠ col r := by
          intro e
          have hc : c = (row r, col r) := Prod.ext hi e
          exact hdiag r hm (hc ▸ h)
        simp [hj]
      · simp [hi]
    · rw [hβ r hm j, zero_mul]
  exact hsupp c h j

omit [DecidableEq I] [DecidableEq J] [DecidableEq W] in
/-- A quotient-frame variation can be paired with the coefficients of a
genuine product-basis variation using the differentiated kernel identity. -/
theorem owner_motion_trace {K : Type*} [CommRing K]
    (Q D : Matrix W (I × J) K) (B C : Matrix (I × J) R K)
    (β : Matrix R W K) (h : D * B = -(Q * C)) :
    (D * (B * β)).trace = -((Q * C) * β).trace := by
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.trace_neg]

omit [Fintype W] [DecidableEq I] [DecidableEq J] [DecidableEq W] in
/-- Realize the linearized equation for a single common quotient, in
any coordinates with a left inverse to the product columns. -/
theorem common_linear_motion {K : Type*} [CommRing K] [DecidableEq R]
    (Q : Matrix W (I × J) K) (B C : Matrix (I × J) R K)
    (P : Matrix R (I × J) K) (h : P * B = 1) :
    ∃ D : Matrix W (I × J) K, D * B = -(Q * C) := by
  refine ⟨-(Q * C) * P, ?_⟩
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

#print axioms owner_motion_trace
#print axioms common_linear_motion
#print axioms post_annihilation
#print axioms private_pairing
#print axioms expand_kernel_products
#print axioms kill_fixed_diagonals
end RectangularH3.PaperRecord55
