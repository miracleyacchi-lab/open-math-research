import ResearchVerification.Friedland.CommonBorderGlue

/-! Simultaneous elimination of the reserved old coordinates in the
even first-axis width-two construction. In lieu of divided-difference
Vandermonde elimination, use one explicit specialization per slice and
the product of their actual determinant polynomials. -/

namespace ResearchVerification.Friedland.ReservedBorder

open MvPolynomial
open scoped BigOperators
open CommonBorderGlue

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

abbrev Coeff (B : Type) := Option (B ⊕ B)
abbrev Param (I B : Type) := I × (B ⊕ B)
abbrev Other (i : I) := {j : I // j ≠ i}

/-- The actual divided-difference matrix of one slice, with the first
column corresponding to the corner scalar. -/
def localMatrix (t s : I → ℂ) (i : I) :
    Matrix (Other i) (Coeff B) (MvPolynomial (Param I B) ℂ) :=
  fun j c => match c with
    | none => 1
    | some (.inl b) =>
        C ((s j-s i)⁻¹) * (X (j.val,Sum.inl b)-X (i,Sum.inl b))
    | some (.inr b) =>
        C ((t j-t i)⁻¹) * (X (j.val,Sum.inr b)-X (i,Sum.inr b))

/-- An explicit independent row for each reserved coefficient, after
subtracting the row corresponding to the corner coefficient. -/
theorem ideal_transpose_surjective (i : I) (e : Other i ≃ Coeff B) :
    Function.Surjective
      (fun w : Other i → ℂ =>
        fun c : Coeff B => ∑ j, (if c=none ∨ e j=c then (1:ℂ) else 0)*w j) := by
  intro T
  let v : Coeff B → ℂ := fun c =>
    match c with
    | none => T none - ∑ b : B ⊕ B, T (some b)
    | some b => T (some b)
  refine ⟨fun j => v (e j), ?_⟩
  funext c
  have h := e.sum_comp (fun d : Coeff B => (if c=none ∨ d=c then (1:ℂ) else 0)*v d)
  change (∑ j : Other i, (if c=none ∨ e j=c then (1:ℂ) else 0)*v (e j)) = T c
  rw [h]
  cases c with
  | none =>
    simp [Fintype.sum_option, v]
  | some b =>
    simp [Fintype.sum_option, v, ite_mul, Finset.sum_ite_eq']

/-- For each fixed slice independently, choose actual tails realizing
the ideal local matrix. All other slices share these same variables. -/
theorem local_specialization (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (i : I) (e : Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  let x : Param I B → ℂ := fun z =>
    if h : z.1 ≠ i then
      if e ⟨z.1,h⟩ = some z.2 then
        z.2.elim (fun _ => s z.1-s i) (fun _ => t z.1-t i)
      else 0
    else 0
  have hxi (b : B ⊕ B) : x (i,b)=0 := by simp [x]
  have he (j : Other i) (c : Coeff B) :
      eval x (localMatrix t s i j c) =
        if c=none ∨ e j=c then 1 else 0 := by
    cases c with
    | none => simp [localMatrix]
    | some c =>
      cases c with
      | inl b =>
        have hn : s j-s i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (hs h))
        by_cases h : e j=some (Sum.inl b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
      | inr b =>
        have hn : t j-t i ≠ 0 := sub_ne_zero.mpr (fun h => j.property (ht h))
        by_cases h : e j=some (Sum.inr b)
        · simp [localMatrix, x, j.property, h, hn]
        · simp [localMatrix, x, j.property, h]
  refine ⟨x,?_⟩
  have H := ideal_transpose_surjective i e
  intro T
  obtain ⟨v,hv⟩ := H T
  refine ⟨v,?_⟩
  funext c
  have h := congrFun hv c
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, he] using h

/-- Finite product of the nonzero polynomials, with varying column type,
gives a single actual parameter tuple making all slices injective. -/
theorem simultaneous (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I,
      Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec := by
  classical
  choose z hz using fun i => local_specialization t s ht hs i (e i)
  choose Q hQ hgood using fun i =>
    surjectivity_polynomial ((localMatrix t s i).transpose) (z i) (hz i)
  have hprod : (∏ i, Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  have hex : ∃ x : Param I B → ℂ, eval x (∏ i, Q i) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro x
    rw [hn x, map_zero]
  obtain ⟨x,hx⟩ := hex
  have hvals : (∏ i, eval x (Q i)) ≠ 0 := by simpa only [map_prod] using hx
  exact ⟨x,fun i => hgood i x (Finset.prod_ne_zero_iff.mp hvals i (Finset.mem_univ i))⟩

/-- A transpose right inverse gives an actual left inverse; this does
not assume the independently chosen local matrices are the same. -/
theorem kernel_zero (t s : I → ℂ) (x : Param I B → ℂ) (i : I)
    (h : Function.Surjective (((localMatrix t s i).transpose).map (eval x)).mulVec)
    (f : Coeff B → ℂ)
    (hf : ((localMatrix t s i).map (eval x)).mulVec f = 0) : f=0 := by
  let M := (localMatrix t s i).map (eval x)
  have h' : Function.Surjective M.transpose.mulVec := h
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h'
  have hL : A.transpose * M = 1 := by
    have H := congrArg Matrix.transpose hA
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using H
  calc
    f = (1 : Matrix (Coeff B) (Coeff B) ℂ).mulVec f := by simp
    _ = (A.transpose*M).mulVec f := by rw [hL]
    _ = A.transpose.mulVec (M.mulVec f) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [show M.mulVec f=0 from hf]; simp

/-- The same actual long tails work for every slice, and every kernel
of the full reserved-coordinate equation is zero. -/
theorem all_reserved_kernels_zero (t s : I → ℂ)
    (ht : Function.Injective t) (hs : Function.Injective s)
    (e : ∀ i : I, Other i ≃ Coeff B) :
    ∃ x : Param I B → ℂ, ∀ i : I, ∀ f : Coeff B → ℂ,
      ((localMatrix t s i).map (eval x)).mulVec f=0 → f=0 := by
  obtain ⟨x,hx⟩ := simultaneous t s ht hs e
  exact ⟨x,fun i f hf => kernel_zero t s x i (hx i) f hf⟩

#print axioms all_reserved_kernels_zero

end ResearchVerification.Friedland.ReservedBorder
