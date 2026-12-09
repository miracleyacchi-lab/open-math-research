import ResearchVerification.Friedland.EvenBorderWitness
import ResearchVerification.Friedland.OddBorderConormal

/-! Convert the actual odd conormal detector to the original projected
tangent matrix. Only the free-coordinate point construction remains
as an explicit hypothesis. The extra points are fixed genuine factors. -/

namespace ResearchVerification.Friedland.OddBorderWitness

open GroupedCollisionGlue EvenBorderWitness OddBorderConormal OddBorderRadial
open scoped BigOperators

section Basis

variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]

theorem eval_slice_sum (F : I × J × C → K) (x : I → K) (y : J → K) (z : C → K) :
    eval3 F x y z=∑ i, x i*(∑ j, ∑ k, F (i,j,k)*y j*z k) := by
  unfold eval3
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem eval_second [DecidableEq J] (F : I × J × C → K) (x : I → K)
    (j : J) (z : C → K) :
    eval3 F x (unit j) z=∑ i, x i*(∑ k,F (i,j,k)*z k) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  calc
    (∑ l : J, ∑ k : C, F (i,l,k)*unit j l*z k) =
        ∑ l : J, if l=j then ∑ k : C,F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l=j
      · subst l
        simp [unit]
      · simp [unit,hl]
    _ = _ := by simp

theorem eval_third [DecidableEq C] (F : I × J × C → K) (x : I → K)
    (y : J → K) (k : C) :
    eval3 F x y (unit k)=∑ i, x i*(∑ j,F (i,j,k)*y j) := by
  rw [eval_slice_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]

end Basis

variable {I D R : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype R]

theorem odd_border (s : ℕ) (hs : 3 ≤ s)
    (t : I → ℂ) (ht : Function.Injective t)
    (e : ∀ i : I, Fin (2*s) ≃ {j : I // j≠i})
    (X₀ : R → I → ℂ) (Y₀ Z₀ : R → Option D → ℂ)
    (hdet : FreeDetector t X₀ Y₀ Z₀) :
    TensorBorderGlue.BorderWitness (A:=I) (B:=Old s D) (H:=Fin 2)
      (R:=R) (S:=I) := by
  classical
  let E : BorderNormalForm.Axis (Old s D) ≃ TensorBorderGlue.Axis (Old s D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt R I → I → ℂ := fun p =>
    match p with
    | .inl r => X₀ r
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Y₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)
  let Z : TensorBorderGlue.Pt R I → TensorBorderGlue.Axis (Old s D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl r => fun j => padOld (Z₀ r) (E.symm j)
    | .inr i => fun j => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · intro r j
    rfl
  · intro r j
    rfl
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : I → BorderNormalForm.Axis (Old s D) →
        BorderNormalForm.Axis (Old s D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : I) (j k : Old s D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : I) (j : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point ((t i)^2) (zt (t i))) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point ((t i)^2) (zt (t i)) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : I) (k : BorderNormalForm.Axis (Old s D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (yt (t i))) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (yt (t i)) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (yt (t i)) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : I) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (yt (t j)))
          (BorderNormalForm.point ((t j)^2) (zt (t j)))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (yt (t j)) (E.symm b))
        (fun c => BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old s D), ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (yt (t j)) b*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old s D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (yt (t j)) (E.symm b)*
            BorderNormalForm.point ((t j)^2) (zt (t j)) (E.symm c))
          simpa using hs.trans H
    have hp (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ k, F i (.inl h) k*padOld (Z₀ r) k))=0 := by
      have H := hL (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (unit (E (.inl h)))
        (fun k => padOld (Z₀ r) (E.symm k))=0 at H
      rw [eval_second] at H
      calc
        _ = ∑ i, X₀ r i*(∑ k, f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun k => f (i,E (.inl h),k)*padOld (Z₀ r) (E.symm k))
        _ = 0 := H
    have hq (r : R) (h : Fin 2) :
        (∑ i, X₀ r i*(∑ j, F i j (.inl h)*padOld (Y₀ r) j))=0 := by
      have H := hR (.inl r) (unit (E (.inl h)))
      change eval3 f (X₀ r) (fun j => padOld (Y₀ r) (E.symm j))
        (unit (E (.inl h)))=0 at H
      rw [eval_third] at H
      calc
        _ = ∑ i, X₀ r i*(∑ j, f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j)) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          simpa [F] using E.sum_comp (fun j => f (i,j,E (.inl h))*padOld (Y₀ r) (E.symm j))
        _ = 0 := H
    have hF := odd_conormal s hs t ht e X₀ Y₀ Z₀ hdet F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H

#print axioms odd_border

end ResearchVerification.Friedland.OddBorderWitness
