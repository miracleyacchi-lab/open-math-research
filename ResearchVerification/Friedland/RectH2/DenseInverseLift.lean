import ResearchVerification.Friedland.RectH2.ConormalFiniteLift

/-! Original f1228468 §4, dense-right gate: take the reciprocal
direction -1/x rather than x^5-1/x. The cross equation is precisely
P diag(1/x) M diag(1/y) Q = 0. Its consequences are obtained from
the genuine partial tangent at every nonzero deformation. -/
namespace ResearchVerification.Friedland.RectH2.DenseInverseLift

open Matrix MvPolynomial LoewnerNormal ActualNormalProjection
  ConormalElimination ConormalFiniteLift
open scoped BigOperators

theorem inverse_divided (a b : ℂ) (ha : a≠0) (hb : b≠0) (hne : a≠b) :
    (-a⁻¹-(-b⁻¹))/(a-b)=a⁻¹*b⁻¹ := by
  field_simp [ha,hb,sub_ne_zero.mpr hne]
  ring

section Weight
variable {N O : Type} [Fintype N] [Fintype O]
  [DecidableEq N] [DecidableEq O]

theorem inverse_weight (x : N → ℂ) (owner : O → N)
    (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (M : Matrix N O ℂ) (hd : ∀ o,M (owner o) o=0) :
    dividedWeight owner x (fun n => -(x n)⁻¹) M =
      diagonal (fun n => (x n)⁻¹)*M*diagonal (fun o => (x (owner o))⁻¹) := by
  ext n o
  simp only [dividedWeight,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : x n=x (owner o)
  · have h : n=owner o := hx he
    subst n
    simp [hd o]
  · rw [inverse_divided _ _ (hn n) (hn (owner o)) he]
    ring

end Weight

section Recover
variable {N O J K : Type} [Fintype N] [Fintype O] [Fintype J] [Fintype K]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]

/-- At the conic base, zero last slice implies zero actual tensor.
The original shared diagonal and radial equations recover the
other two slices; no additional rank condition is imposed. -/
theorem base_recover (own : N → Bool) (owner : O → N)
    (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (F : Fin 3 × J × K → ℂ)
    (hF : (PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0)
    (h2 : slices owner y z F 2=0) : F=0 := by
  have hF' : (PartialTangent.matrix own
      (conic x (fun n => x n^2+0*(0:ℂ))) y z).transpose.mulVec F=0 := by
    simpa only [zero_mul,add_zero] using hF
  have H := actual_identity own owner hown x (fun _ => 0) hx 0 y z F hF'
  rw [zero_smul,add_zero] at H
  have h1 : slices owner y z F 1=0 := by
    simpa only [h2,Matrix.mul_zero,Matrix.zero_mul,add_zero] using H
  have hC := (conormal_iff own (conic x (fun n => x n^2)) y z F).mp hF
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

end Recover

section Auxiliary
variable {N O J K U V : Type} [Fintype N] [Fintype O] [Fintype J] [Fintype K]

noncomputable def projectedSliceLin (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ) :
    (Fin 3 × J × K → ℂ) →ₗ[ℂ] (U × V → ℂ) where
  toFun F ij := (P*slices owner y z F 2*Q) ij.1 ij.2
  map_add' F G := by
    funext ij
    simp only [slice_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
  map_smul' c F := by
    funext ij
    simp only [slice_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
      Pi.smul_apply,RingHom.id_apply]

variable [DecidableEq J] [DecidableEq K]

noncomputable def projectedSliceMatrix (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (U × V) (Fin 3 × J × K) ℂ :=
  LinearMap.toMatrix' (projectedSliceLin P Q owner y z)

theorem projectedSlice_zero (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (owner : O → N) (y : N → J → ℂ) (z : N → K → ℂ)
    (F : Fin 3 × J × K → ℂ) :
    (projectedSliceMatrix P Q owner y z).mulVec F=0 ↔
      P*slices owner y z F 2*Q=0 := by
  rw [projectedSliceMatrix,LinearMap.toMatrix'_mulVec]
  constructor
  · intro h
    ext i j
    exact congrFun h (i,j)
  · intro h
    funext ij
    exact congrArg (fun A : Matrix U V ℂ => A ij.1 ij.2) h

end Auxiliary

noncomputable def inverseFirst {N : Type} (x : N → ℂ) (n : N) :
    Fin 3 → MvPolynomial Unit ℂ :=
  ![C 1,C (x n), C (x n^2)+X ()*C (-(x n)⁻¹)]

theorem eval_inverseFirst {N : Type} (x : N → ℂ) (e : ℂ) (n : N) (i : Fin 3) :
    eval (fun _ : Unit => e) (inverseFirst x n i)=
      conic x (fun n => x n^2+e*(-(x n)⁻¹)) n i := by
  fin_cases i <;> simp [inverseFirst,conic]

section Polynomial
variable {N J K : Type} [DecidableEq J] [DecidableEq K]

noncomputable def inversePrimary (own : N → Bool) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) :
    Matrix (PartialTangent.Col (Fin 3) J K N) (Fin 3 × J × K)
      (MvPolynomial Unit ℂ) :=
  (PartialTangent.matrix own (inverseFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k))).transpose

theorem eval_inversePrimary (own : N → Bool) (x : N → ℂ)
    (y : N → J → ℂ) (z : N → K → ℂ) (e : ℂ) :
    (inversePrimary own x y z).map (eval (fun _ : Unit => e)) =
      (PartialTangent.matrix own
        (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z).transpose := by
  have h := PartialTangent.eval_matrix own (inverseFirst x)
    (fun n j => C (y n j)) (fun n k => C (z n k)) (fun _ : Unit => e)
  ext i j
  have h' := congrArg (fun M : Matrix (Fin 3 × J × K) (PartialTangent.Col (Fin 3) J K N) ℂ => M j i) h
  simpa only [inversePrimary,Matrix.map_apply,Matrix.transpose_apply,eval_inverseFirst,eval_C] using h'

end Polynomial

section Lift
variable {N O J K U V : Type}
  [Fintype N] [Fintype O] [Fintype J] [Fintype K] [Fintype U] [Fintype V]
  [DecidableEq N] [DecidableEq O] [DecidableEq J] [DecidableEq K]

/-- The reciprocal cross equation gives the same genuine nonzero
finite lift as in the paper. The actual support matrices will
discharge the displayed three-moment criterion. -/
theorem exists_inverse_tangent (P : Matrix U N ℂ) (Q : Matrix O V ℂ)
    (own : N → Bool) (owner : O → N) (hown : ∀ o,own (owner o)=true)
    (x : N → ℂ) (hx : Function.Injective x) (hn : ∀ n,x n≠0)
    (y : N → J → ℂ) (z : N → K → ℂ)
    (hP : P*leftFactors y=0) (hQ : rightFactors owner z*Q=0)
    (L : Matrix J N ℂ) (R : Matrix O K ℂ)
    (hL : L*leftFactors y=1) (hR : rightFactors owner z*R=1)
    (hkill : ∀ M : Matrix N O ℂ,
      P*M=0 → M*Q=0 → P*diagonal x*M=0 →
      M*diagonal (x ∘ owner)*Q=0 →
      (P*diagonal (fun n => (x n)⁻¹))*M*
        (diagonal (fun o => (x (owner o))⁻¹)*Q)=0 → M=0) :
    ∃ e : ℂ,e≠0 ∧ PartialTangent.At own
      (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z := by
  classical
  let P' := P*diagonal (fun n => (x n)⁻¹)
  let Q' := diagonal (fun o => (x (owner o))⁻¹)*Q
  let A := inversePrimary own x y z
  let B := (projectedSliceMatrix P' Q' owner y z).map
    (C : ℂ →+* MvPolynomial Unit ℂ)
  have hB (e : ℂ) : B.map (eval (fun _ : Unit => e)) =
      projectedSliceMatrix P' Q' owner y z := by
    ext i j
    exact eval_C _
  have h0 : ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => 0))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => 0))).mulVec F=0 → F=0 := by
    intro F hF hAux
    rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hF
    have hF0 : (PartialTangent.matrix own
      (conic x (fun n => x n^2)) y z).transpose.mulVec F=0 := by
      simpa only [zero_mul,add_zero] using hF
    have H := actual_identity own owner hown x (fun n => -(x n)⁻¹) hx 0 y z F hF
    rw [zero_smul,add_zero] at H
    have hPM := slice_left_zero P owner y z F 2 hP
    have hMQ := slice_right_zero Q owner y z F 2 hQ
    have hm := base_moments P Q _ _ x (x ∘ owner) hPM hMQ
      (slice_left_zero P owner y z F 1 hP)
      (slice_right_zero Q owner y z F 1 hQ) H
    rw [hB] at hAux
    have h2 := hkill _ hPM hMQ hm.1 hm.2
      ((projectedSlice_zero P' Q' owner y z F).mp hAux)
    exact base_recover own owner hown x hx y z L R hL hR F hF0 h2
  have himp : ∀ e : ℂ,e≠0 → ∀ F : Fin 3 × J × K → ℂ,
      (A.map (eval (fun _ : Unit => e))).mulVec F=0 →
      (B.map (eval (fun _ : Unit => e))).mulVec F=0 := by
    intro e he F hF
    rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hF
    have hC := (conormal_iff own
      (conic x (fun n => x n^2+e*(-(x n)⁻¹))) y z F).mp hF
    have hd (o : O) : slices owner y z F 2 (owner o) o=0 :=
      hC.1 (owner o) (hown o) 2
    have H := actual_identity own owner hown x (fun n => -(x n)⁻¹) hx e y z F hF
    have Hcross := projected_equation P Q _ _ _ x (x ∘ owner) e he
      (slice_left_zero P owner y z F 2 hP)
      (slice_right_zero Q owner y z F 2 hQ)
      (slice_left_zero P owner y z F 1 hP) H
    rw [inverse_weight x owner hx hn _ hd] at Hcross
    rw [hB]
    apply (projectedSlice_zero P' Q' owner y z F).mpr
    simpa only [P',Q',Matrix.mul_assoc] using Hcross
  obtain ⟨e,he,hA⟩ := FiniteDeformation.finite_lift A B h0 himp
  rw [show A=inversePrimary own x y z from rfl,eval_inversePrimary] at hA
  refine ⟨e,he,(PartialTangent.at_iff_surjective _ _ _ _).mpr ?_⟩
  simpa only [Matrix.transpose_transpose] using
    FiniteDeformation.transpose_surjective _ hA

end Lift

#print axioms inverse_divided
#print axioms inverse_weight
#print axioms base_recover
#print axioms projectedSlice_zero
#print axioms eval_inverseFirst
#print axioms eval_inversePrimary
#print axioms exists_inverse_tangent
end ResearchVerification.Friedland.RectH2.DenseInverseLift
