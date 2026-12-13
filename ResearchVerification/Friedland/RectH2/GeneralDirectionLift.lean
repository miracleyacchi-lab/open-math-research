import ResearchVerification.Friedland.RectH2.ConormalFiniteLift

/-! Original b2e8c890 §5: the second nonzero finite lift uses
the genuine conic direction w, after the first repair parameter is
fixed. The auxiliary equation is a consequence of the true arms
for every nonzero conic parameter. This generalizes the actual normal
argument to an arbitrary fixed direction, including rational poles. -/
namespace ResearchVerification.Friedland.RectH2.GeneralDirectionLift

open Matrix MvPolynomial LoewnerNormal ActualNormalProjection
open ConormalElimination (leftFactors rightFactors slice_left_zero slice_right_zero slice_recover)
open ConormalFiniteLift (slice_add slice_smul)
open scoped BigOperators

section Linearity
variable {N O J K U V : Type} [Fintype J] [Fintype K]

theorem divided_add (owner : O → N) (x w : N → ℂ)
    (A B : Matrix N O ℂ) :
    dividedWeight owner x w (A+B)=
      dividedWeight owner x w A+dividedWeight owner x w B := by
  ext i j
  simp only [dividedWeight,Matrix.add_apply,mul_add]

theorem divided_smul (owner : O → N) (x w : N → ℂ)
    (c : ℂ) (A : Matrix N O ℂ) :
    dividedWeight owner x w (c • A)=
      c • dividedWeight owner x w A := by
  ext i j
  simp only [dividedWeight,Matrix.smul_apply,smul_eq_mul]
  ring

variable [Fintype N] [Fintype O]

/-- The auxiliary map is on actual conormal tensors, not free slices. -/
noncomputable def auxiliaryLin (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x w : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    (Fin 3 × J × K → ℂ) →ₗ[ℂ] (U × V → ℂ) where
  toFun F ij := (P*dividedWeight owner x w
    (slices owner y z F 2)*Q) ij.1 ij.2
  map_add' F G := by
    funext ij
    simp only [slice_add,divided_add,Matrix.mul_add,Matrix.add_mul,
      Matrix.add_apply,Pi.add_apply]
  map_smul' c F := by
    funext ij
    simp only [slice_smul,divided_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply]

variable [DecidableEq J] [DecidableEq K]

noncomputable def auxiliaryMatrix (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x w : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (auxiliaryLin P Q owner x w y z)

theorem auxiliary_zero_iff (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (x w : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) (F : Fin 3 × J × K → ℂ) :
    (auxiliaryMatrix P Q owner x w y z).mulVec F=0 ↔
      P*dividedWeight owner x w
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

noncomputable def polyFirst (x w : N → ℂ) (n : N) : Fin 3 → MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (w n)]

omit [DecidableEq J] [DecidableEq K] in
theorem eval_polyFirst (x w : N → ℂ) (e : ℂ) (n : N) (i : Fin 3) :
    eval (fun _ : Unit => e) (polyFirst x w n i)=
      conic x (fun n => x n^2+e*w n) n i := by
  fin_cases i <;> simp [polyFirst,conic]

noncomputable def primary (own : N → Bool) (x w : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (polyFirst x w)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose

theorem eval_primary (own : N → Bool) (x w : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) (e : ℂ) :
    (primary own x w y z).map (eval (fun _ : Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*w n)) y z).transpose := by
  have h := PartialTangent.eval_matrix own (polyFirst x w)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _ : Unit => e)
  ext i j
  have h' := congrArg (fun M : Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [primary,Matrix.map_apply,Matrix.transpose_apply,eval_polyFirst,eval_C] using h'


end Polynomial

section Lift
variable {N O J K U V : Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]

omit [Fintype U] [Fintype V] in
theorem conormal_base_zero (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x w : N → ℂ) (hx : Function.Injective x)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (hkill : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 →
      P*diagonal x*M=0 → M*diagonal (x ∘ owner)*Q=0 →
      P*dividedWeight owner x w M*Q=0 →
      (∀ o,M (owner o) o=0) → M=0)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (hAux : P*dividedWeight owner x w
      (slices owner y z F 2)*Q=0) : F=0 := by
  have hF' : (PartialTangent.matrix own
      (conic x (fun n => x n^2+0*w n)) y z).transpose.mulVec F=0 := by
    simpa only [zero_mul,add_zero] using hF
  have H := actual_identity own owner hown x w hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have hPM := slice_left_zero P owner y z F 2 hP
  have hMQ := slice_right_zero Q owner y z F 2 hQ
  have hMom := base_moments P Q _ _ x (x ∘ owner) hPM hMQ
    (slice_left_zero P owner y z F 1 hP)
    (slice_right_zero Q owner y z F 1 hQ) H
  have hC := (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
  have hdiag (o : O) : slices owner y z F 2 (owner o) o=0 :=
    hC.1 (owner o) (hown o) 2
  have h2 := hkill _ hPM hMQ hMom.1 hMom.2 hAux hdiag
  have h1 : slices owner y z F 1=0 := by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have h0 : slices owner y z F 0=0 := by
    ext n o
    have hh := conic_left x (fun n => x n^2) y z F n (owner o) (hC.2.2 n)
    change slices owner y z F 0 n o + x n*slices owner y z F 1 n o +
      x n^2*slices owner y z F 2 n o=0 at hh
    simpa only [h1,h2,Matrix.zero_apply,mul_zero,add_zero] using hh
  funext a
  obtain ⟨i,j,k⟩ := a
  fin_cases i
  · exact slice_recover owner y z L R hL hR F 0 h0 j k
  · exact slice_recover owner y z L R hL hR F 1 h1 j k
  · exact slice_recover owner y z L R hL hR F 2 h2 j k


theorem exists_actual_tangent (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x w : N → ℂ) (hx : Function.Injective x)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (hkill : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 →
      P*diagonal x*M=0 → M*diagonal (x ∘ owner)*Q=0 →
      P*dividedWeight owner x w M*Q=0 →
      (∀ o,M (owner o) o=0) → M=0) :
    ∃ e : ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*w n)) y z := by
  classical
  let A := primary own x w y z
  let B := (auxiliaryMatrix P Q owner x w y z).map (C : ℂ →+* MvPolynomial Unit ℂ)
  have hB (e : ℂ) : B.map (eval (fun _ : Unit => e)) =
      auxiliaryMatrix P Q owner x w y z := by
    ext i j
    exact eval_C _
  have h0 : ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => 0))).mulVec F=0 → F=0 := by
    intro F hF hAux
    rw [show A=primary own x w y z from rfl,eval_primary] at hF
    simp only [zero_mul,add_zero] at hF
    rw [hB] at hAux
    exact conormal_base_zero P Q own owner hown x w hx y z hP hQ L R hL hR
      hkill F hF ((auxiliary_zero_iff P Q owner x w y z F).mp hAux)
  have himp : ∀ e : ℂ,e≠0 → ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => e))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => e))).mulVec F=0 := by
    intro e he F hF
    rw [show A=primary own x w y z from rfl,eval_primary] at hF
    rw [hB]
    apply (auxiliary_zero_iff P Q owner x w y z F).mpr
    have H := actual_identity own owner hown x w hx e y z F hF
    exact projected_equation P Q _ _ _ x (x ∘ owner) e he
      (slice_left_zero P owner y z F 2 hP)
      (slice_right_zero Q owner y z F 2 hQ)
      (slice_left_zero P owner y z F 1 hP) H
  obtain ⟨e,he,hA⟩ := FiniteDeformation.finite_lift A B h0 himp
  rw [show A=primary own x w y z from rfl,eval_primary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA


end Lift

#print axioms divided_add
#print axioms divided_smul
#print axioms auxiliary_zero_iff
#print axioms eval_polyFirst
#print axioms eval_primary
#print axioms conormal_base_zero
#print axioms exists_actual_tangent
end ResearchVerification.Friedland.RectH2.GeneralDirectionLift
