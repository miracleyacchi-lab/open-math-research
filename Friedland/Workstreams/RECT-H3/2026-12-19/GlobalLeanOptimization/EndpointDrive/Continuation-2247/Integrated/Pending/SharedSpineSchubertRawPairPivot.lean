import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import SharedSpinePivotSectionBase
import Mathlib.LinearAlgebra.Matrix.Rank
namespace RectangularH3.SharedSpine
open Matrix
abbrev MarkPairArm (a b R : ℕ) := Fin R ⊕ (Fin a ⊕ Fin b)

/-- The literal raw pair-normal constraint array: all shared radial rows,
and the complete two unprojectivized first/second arms of one chosen mark. -/
def rawPairNormalConstraint {K : Type} [CommRing K] {a b R : ℕ}
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K) (s : Fin R) :
    Matrix (MarkPairArm a b R) (Fin a × Fin b) K :=
  fun l ij => match l with
  | .inl j => x j ij.1 * y j ij.2
  | .inr (.inl r) => if ij.1 = r then y s ij.2 else 0
  | .inr (.inr r) => if ij.2 = r then x s ij.1 else 0

theorem rawPairNormalConstraint_map {K L : Type} [CommRing K] [CommRing L]
    {a b R : ℕ} (x : Fin R → Fin a → K) (y : Fin R → Fin b → K) (s : Fin R)
    (f : K →+* L) :
    (rawPairNormalConstraint x y s).map f =
      rawPairNormalConstraint (fun i h => f (x i h)) (fun i h => f (y i h)) s := by
  ext l ij
  rcases l with j | i | j
  · simp [rawPairNormalConstraint]
  · by_cases h : ij.1 = i <;> simp [rawPairNormalConstraint,h]
  · by_cases h : ij.2 = j <;> simp [rawPairNormalConstraint,h]

theorem rawPairNormalConstraint_kernel_literal {K : Type} [Field K] {a b R : ℕ}
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K) (s : Fin R)
    (F : Fin a × Fin b → K) :
    rawPairNormalConstraint x y s *ᵥ F = 0 ↔
    (∀ j, (∑ ij, (x j ij.1 * y j ij.2) * F ij) = 0) ∧
    (∀ u : Fin a → K, ∀ v : Fin b → K,
      (∑ ij, (u ij.1 * y s ij.2 + x s ij.1 * v ij.2) * F ij) = 0) := by
  classical
  constructor
  · intro h
    refine ⟨fun j => congrFun h (Sum.inl j),?_⟩
    intro u v
    have hU (i : Fin a) : ∑ ij, (if ij.1 = i then y s ij.2 else 0) * F ij = 0 :=
      congrFun h (Sum.inr (Sum.inl i))
    have hV (j : Fin b) : ∑ ij, (if ij.2 = j then x s ij.1 else 0) * F ij = 0 :=
      congrFun h (Sum.inr (Sum.inr j))
    calc
      _ = (∑ i, u i * ∑ ij, (if ij.1 = i then y s ij.2 else 0) * F ij) +
          (∑ j, v j * ∑ ij, (if ij.2 = j then x s ij.1 else 0) * F ij) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j : Fin b => fun ij : Fin a × Fin b => v j * ((if ij.2 = j then x s ij.1 else 0) * F ij)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [Finset.sum_eq_single ij.1 (fun i _ hi => by simp [Ne.symm hi])
          (fun hi => (hi (Finset.mem_univ _)).elim),
          Finset.sum_eq_single ij.2 (fun j _ hj => by simp [Ne.symm hj])
          (fun hj => (hj (Finset.mem_univ _)).elim)]
        simp
        ring
      _ = 0 := by simp only [hU,hV,mul_zero,Finset.sum_const_zero,add_zero]
  · rintro ⟨hr,ha⟩
    funext l
    rcases l with j | i | j
    · exact hr j
    · have h := ha (Pi.single i 1) 0
      simp only [Pi.zero_apply, mul_zero,add_zero] at h
      change ∑ ij, (if ij.1 = i then y s ij.2 else 0) * F ij = 0
      convert h using 1
      apply Finset.sum_congr rfl
      intro ij _
      by_cases hi : ij.1 = i <;> simp [hi]
    · have h := ha 0 (Pi.single j 1)
      simp only [Pi.zero_apply,zero_mul,zero_add] at h
      change ∑ ij, (if ij.2 = j then x s ij.1 else 0) * F ij = 0
      convert h using 1
      apply Finset.sum_congr rfl
      intro ij _
      by_cases hj : ij.2 = j <;> simp [hj]

#print axioms rawPairNormalConstraint_kernel_literal
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix
variable {K p u q : Type} [CommRing K] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

/-- Denominator-free fixed pivot frame on the original selected free columns. -/
def pivotKernelFrame (B : Matrix p p K) (C : Matrix p q K) :
    Matrix (p ⊕ q) q K :=
  Sum.elim (-(B.adjugate * C)) (B.det • (1 : Matrix q q K))

theorem pivotKernelFrame_mulVec (B : Matrix p p K) (C : Matrix p q K) (z : q → K) :
    pivotKernelFrame B C *ᵥ z =
      Sum.elim (-(B.adjugate *ᵥ (C *ᵥ z))) (B.det • z) := by
  funext i
  cases i with
  | inl i =>
    change ((-(B.adjugate * C)) *ᵥ z) i = _
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    rfl
  | inr i =>
    change ((B.det • (1 : Matrix q q K)) *ᵥ z) i = _
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl

omit [Fintype q] in
theorem pivotKernelFrame_map {F : Type} [CommRing F]
    (B : Matrix p p K) (C : Matrix p q K) (f : K →+* F) :
    (pivotKernelFrame B C).map f = pivotKernelFrame (B.map f) (C.map f) := by
  ext i j
  cases i with
  | inl i =>
    change f (-(B.adjugate * C) i j) = -((B.map f).adjugate * C.map f) i j
    rw [map_neg]
    have hm := Matrix.map_mul (L := B.adjugate) (M := C) (f := f)
    have hf := congrFun (congrFun hm i) j
    change f ((B.adjugate * C) i j) = _ at hf
    have hag : B.adjugate.map f = (B.map f).adjugate := f.map_adjugate B
    rw [hf,hag]
  | inr i =>
    change f (B.det * (1 : Matrix q q K) i j) = (B.map f).det * (1 : Matrix q q F) i j
    rw [map_mul, f.map_det]
    by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem pivotKernelFrame_has_exact_range {F : Type} [Field F]
    (B : Matrix p p F) (C : Matrix p q F) (D : Matrix u p F) (E : Matrix u q F)
    (hB : B.det ≠ 0) (hSchur : (B.det • E : Matrix u q F) = D * B.adjugate * C) :
    LinearMap.range (pivotKernelFrame B C).mulVecLin =
      LinearMap.ker (Matrix.fromBlocks B C D E).mulVecLin := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      pivotKernelFrame_mulVec,Matrix.fromBlocks_mulVec]
    have H := pivot_kernel_section B C D E hSchur z
    dsimp only at H
    change Sum.elim (B *ᵥ (-(B.adjugate *ᵥ (C *ᵥ z))) + C *ᵥ (B.det • z))
      (D *ᵥ (-(B.adjugate *ᵥ (C *ᵥ z))) + E *ᵥ (B.det • z)) = 0
    rw [H.1,H.2]
    funext i
    cases i <;> rfl
  · intro hx
    have ha := LinearMap.mem_ker.mp hx
    rw [Matrix.mulVecLin_apply,Matrix.fromBlocks_mulVec] at ha
    have ht : B *ᵥ (x ∘ Sum.inl) + C *ᵥ (x ∘ Sum.inr) = 0 := by
      funext i
      exact congrFun ha (Sum.inl i)
    have H := pivot_section_reads_base B C hB (x ∘ Sum.inl) (x ∘ Sum.inr) ht
    refine ⟨B.det⁻¹ • (x ∘ Sum.inr),?_⟩
    rw [Matrix.mulVecLin_apply,pivotKernelFrame_mulVec,H.1,H.2]
    funext i
    cases i <;> rfl
#print axioms pivotKernelFrame_has_exact_range
end RectangularH3.SharedSpine

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
theorem actual_normal_fixed_pivot_polynomial_frame
    {K Z p u q : Type} [Field K] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype u]
    (B : Matrix p p (MvPolynomial Z K)) (C : Matrix p q (MvPolynomial Z K))
    (D : Matrix u p (MvPolynomial Z K)) (E : Matrix u q (MvPolynomial Z K))
    (good : (Z → K) → Prop)
    (hrank : ∀ x, good x → ((Matrix.fromBlocks B C D E).map (eval x)).rank ≤ Fintype.card p)
    (x₀ : Z → K) (hg₀ : good x₀) (hd₀ : (B.map (eval x₀)).det ≠ 0)
    (target : Matrix (p ⊕ q) q K) (htinj : Function.Injective target.mulVec)
    (ht : LinearMap.range target.mulVecLin =
       LinearMap.ker ((Matrix.fromBlocks B C D E).map (eval x₀)).mulVecLin) :
    ∃ N : Matrix (p ⊕ q) q (MvPolynomial Z K), N.map (eval x₀) = target ∧
      ∀ x, good x → (B.map (eval x)).det ≠ 0 →
        LinearMap.range (N.map (eval x)).mulVecLin =
           LinearMap.ker ((Matrix.fromBlocks B C D E).map (eval x)).mulVecLin := by
  classical
  let M := Matrix.fromBlocks B C D E
  let P := pivotKernelFrame B C
  have hp (x : Z → K) (hg : good x) (hd : (B.map (eval x)).det ≠ 0) :
      LinearMap.range (P.map (eval x)).mulVecLin = LinearMap.ker (M.map (eval x)).mulVecLin := by
    rw [pivotKernelFrame_map]
    let Bₓ := B.map (eval x)
    let Cₓ := C.map (eval x)
    let Dₓ := D.map (eval x)
    let Eₓ := E.map (eval x)
    have hM : M.map (eval x) = Matrix.fromBlocks Bₓ Cₓ Dₓ Eₓ := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [hM]
    apply pivotKernelFrame_has_exact_range Bₓ Cₓ Dₓ Eₓ hd
    apply all_bordered_adjugate_relation Bₓ Cₓ Dₓ Eₓ hd
    intro i j
    let r : p ⊕ Unit → p ⊕ u := Sum.elim Sum.inl (fun _ => Sum.inr i)
    let c : p ⊕ Unit → p ⊕ q := Sum.elim Sum.inl (fun _ => Sum.inr j)
    let S := (M.map (eval x)).submatrix r c
    have hS : S = Matrix.fromBlocks Bₓ (fun k _ => Cₓ k j)
      (fun _ k => Dₓ i k) (fun _ _ => Eₓ i j) := by
      ext i' j'
      cases i' <;> cases j' <;> rfl
    rw [← hS]
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := (Matrix.rank_submatrix_le (M.map (eval x)) r c).trans (hrank x hg)
    rw [hfull,Fintype.card_sum,Fintype.card_unit] at hle
    omega
  have hmem (j : q) : ∃ v, (P.map (eval x₀)) *ᵥ v = target.col j := by
    have hh : target.col j ∈ LinearMap.range target.mulVecLin :=
      ⟨Pi.single j 1,by simp [Matrix.mulVec_single]⟩
    rw [ht, ← hp x₀ hg₀ hd₀] at hh
    exact hh
  choose v hv using hmem
  let S : Matrix q q K := fun i j => v j i
  have hS : P.map (eval x₀) * S = target := by
    ext i j
    exact congrFun (hv j) i
  have hs : Function.Injective S.mulVec := by
    intro a b hab
    apply htinj
    rw [← hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab]
  have hs' : Function.Surjective S.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hs)
  refine ⟨P * S.map MvPolynomial.C, ?_, ?_⟩
  · rw [Matrix.map_mul]
    change P.map (eval x₀) * (S.map MvPolynomial.C).map (eval x₀) = _
    have hsc : (S.map MvPolynomial.C).map (eval x₀) = S := by ext; simp
    rw [hsc,hS]
  · intro x hg hd
    rw [Matrix.map_mul]
    change LinearMap.range (P.map (eval x) * (S.map MvPolynomial.C).map (eval x)).mulVecLin = _
    have hsc : (S.map MvPolynomial.C).map (eval x) = S := by ext; simp
    rw [hsc,Matrix.mulVecLin_mul,LinearMap.range_comp_of_range_eq_top,
      hp x hg hd]
    exact LinearMap.range_eq_top.mpr hs'
#print axioms actual_normal_fixed_pivot_polynomial_frame
end RectangularH3.SharedSpine
