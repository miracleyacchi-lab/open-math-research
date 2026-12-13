import ResearchVerification.Friedland.RectH2.ConormalElimination
import ResearchVerification.Friedland.RectH2.ChartFactorBases

/-! Original 206ad431 §3.1 finite nonzero specialization, applied to
the genuine tangent and the original constant projected Laurent
equations on the tensor. The auxiliary map is linear in the actual
conormal tensor and follows from the tangent at every nonzero parameter.
This isolates the final geometric lift, not an assumption of it. -/
namespace ResearchVerification.Friedland.RectH2.ConormalFiniteLift

open Matrix MvPolynomial LoewnerNormal ActualNormalProjection ConormalElimination
open scoped BigOperators

section Linearity
variable {N O J K U V : Type} [Fintype J] [Fintype K]

theorem slice_add (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (F G : Fin 3 × J × K → ℂ) (i : Fin 3) :
    slices owner y z (F+G) i=slices owner y z F i+slices owner y z G i := by
  ext a b
  change (∑ j : J,∑ k : K,(y a j*z (owner b) k)*(F (i,j,k)+G (i,j,k))) =
    (∑ j : J,∑ k : K,(y a j*z (owner b) k)*F (i,j,k))+
    (∑ j : J,∑ k : K,(y a j*z (owner b) k)*G (i,j,k))
  simp only [mul_add,Finset.sum_add_distrib]

theorem slice_smul (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (c : ℂ) (F : Fin 3 × J × K → ℂ) (i : Fin 3) :
    slices owner y z (c • F) i=c • slices owner y z F i := by
  ext a b
  change (∑ j : J,∑ k : K,(y a j*z (owner b) k)*(c*F (i,j,k))) =
    c*(∑ j : J,∑ k : K,(y a j*z (owner b) k)*F (i,j,k))
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem laurent_add (x : N → ℂ) (y : O → ℂ) (A B : Matrix N O ℂ) :
    LaurentProjection.laurentWeight x y (A+B)=
      LaurentProjection.laurentWeight x y A+LaurentProjection.laurentWeight x y B := by
  ext i j
  simp only [LaurentProjection.laurentWeight,LaurentProjection.weight,Matrix.add_apply]
  ring

theorem laurent_smul (x : N → ℂ) (y : O → ℂ) (c : ℂ) (A : Matrix N O ℂ) :
    LaurentProjection.laurentWeight x y (c • A)=
      c • LaurentProjection.laurentWeight x y A := by
  ext i j
  simp only [LaurentProjection.laurentWeight,LaurentProjection.weight,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

variable [Fintype N] [Fintype O]

/-- The auxiliary map is on actual conormal tensors, not free slices. -/
noncomputable def auxiliaryLin (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    (Fin 3 × J × K → ℂ) →ₗ[ℂ] (U × V → ℂ) where
  toFun F ij := (P*LaurentProjection.laurentWeight x (x ∘ owner)
    (slices owner y z F 2)*Q) ij.1 ij.2
  map_add' F G := by
    funext ij
    simp only [slice_add,laurent_add,Matrix.mul_add,Matrix.add_mul,
      Matrix.add_apply,Pi.add_apply]
  map_smul' c F := by
    funext ij
    simp only [slice_smul,laurent_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

variable [DecidableEq J] [DecidableEq K]

noncomputable def auxiliaryMatrix (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (auxiliaryLin P Q owner x y z)

theorem auxiliary_zero_iff (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) (F : Fin 3 × J × K → ℂ) :
    (auxiliaryMatrix P Q owner x y z).mulVec F=0 ↔
      P*LaurentProjection.laurentWeight x (x ∘ owner)
        (slices owner y z F 2)*Q=0 := by
  rw [auxiliaryMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    funext ij
    exact congrArg (fun A : Matrix U V ℂ => A ij.1 ij.2) h

end Linearity

section Polynomial
variable {N J K : Type} [DecidableEq J] [DecidableEq K]

noncomputable def polyFirst (x : N → ℂ) (n : N) : Fin 3 → MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (direction x n)]

omit [DecidableEq J] [DecidableEq K] in
theorem eval_polyFirst (x : N → ℂ) (e : ℂ) (n : N) (i : Fin 3) :
    eval (fun _ : Unit => e) (polyFirst x n i)=
      conic x (fun n => x n^2+e*direction x n) n i := by
  fin_cases i <;> simp [polyFirst,conic]

noncomputable def primary (own : N → Bool) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (polyFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose

theorem eval_primary (own : N → Bool) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) (e : ℂ) :
    (primary own x y z).map (eval (fun _ : Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*direction x n)) y z).transpose := by
  have h := PartialTangent.eval_matrix own (polyFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _ : Unit => e)
  ext i j
  have h' := congrArg (fun M : Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [primary,Matrix.map_apply,Matrix.transpose_apply,eval_polyFirst,eval_C] using h'

end Polynomial

section Lift
variable {N O J K U V : Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]

/-- The original finite deformation proves actual partial tangent
fullness once the exact residual chart separates the last slice. -/
theorem exists_actual_tangent (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (hkill : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 →
      P*diagonal x*M=0 → M*diagonal (x ∘ owner)*Q=0 →
      P*LaurentProjection.laurentWeight x (x ∘ owner) M*Q=0 →
      (∀ o,M (owner o) o=0) → M=0) :
    ∃ e : ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*direction x n)) y z := by
  classical
  let A := primary own x y z
  let B := (auxiliaryMatrix P Q owner x y z).map (C : ℂ →+* MvPolynomial Unit ℂ)
  have hB (e : ℂ) : B.map (eval (fun _ : Unit => e)) =
      auxiliaryMatrix P Q owner x y z := by
    ext i j
    exact eval_C _
  have h0 : ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => 0))).mulVec F=0 → F=0 := by
    intro F hF hAux
    rw [show A=primary own x y z from rfl,eval_primary] at hF
    simp only [zero_mul,add_zero] at hF
    rw [hB] at hAux
    exact conormal_base_zero P Q own owner hown x hx y z hP hQ L R hL hR
      hkill F hF ((auxiliary_zero_iff P Q owner x y z F).mp hAux)
  have himp : ∀ e : ℂ,e≠0 → ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => e))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => e))).mulVec F=0 := by
    intro e he F hF
    rw [show A=primary own x y z from rfl,eval_primary] at hF
    rw [hB]
    exact (auxiliary_zero_iff P Q owner x y z F).mpr
      (conormal_auxiliary P Q own owner hown x hx hn e he y z hP hQ F hF)
  obtain ⟨e,he,hA⟩ := FiniteDeformation.finite_lift A B h0 himp
  rw [show A=primary own x y z from rfl,eval_primary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA

end Lift

#print axioms slice_add
#print axioms slice_smul
#print axioms laurent_add
#print axioms laurent_smul
#print axioms auxiliary_zero_iff
#print axioms eval_polyFirst
#print axioms eval_primary
#print axioms exists_actual_tangent
end ResearchVerification.Friedland.RectH2.ConormalFiniteLift
