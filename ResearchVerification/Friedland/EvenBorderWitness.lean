import ResearchVerification.Friedland.TensorBorderDuality
import ResearchVerification.Friedland.EvenBorderConormal

/-! Actual polynomial border witness for arbitrary even first axis.
All old points are paired unit points on the free coordinates; the
extra points are the actual normal-form heads and reserved tails. -/

namespace ResearchVerification.Friedland.EvenBorderWitness

open GroupedCollisionGlue
open EvenBorderConormal
open scoped BigOperators

section Basis

variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C]
  [DecidableEq I] [DecidableEq J] [DecidableEq C]

def unit {A : Type*} [DecidableEq A] (a : A) (b : A) : K :=
  if b=a then 1 else 0

omit [DecidableEq J] [DecidableEq C] in
theorem eval_first (F : I × J × C → K) (i : I) (y : J → K) (z : C → K) :
    eval3 F (unit i) y z = ∑ j, ∑ k, F (i,j,k)*y j*z k := by
  unfold eval3
  rw [Fintype.sum_prod_type]
  calc
    (∑ h : I, ∑ q : J × C, F (h,q)*unit i h*y q.1*z q.2) =
        ∑ h : I, if h=i then ∑ q : J × C, F (i,q)*y q.1*z q.2 else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=i
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp [Fintype.sum_prod_type]

omit [DecidableEq C] in
theorem eval_first_second (F : I × J × C → K) (i : I) (j : J) (z : C → K) :
    eval3 F (unit i) (unit j) z = ∑ k, F (i,j,k)*z k := by
  rw [eval_first]
  calc
    (∑ h : J, ∑ k : C, F (i,h,k)*unit j h*z k) =
        ∑ h : J, if h=j then ∑ k : C, F (i,j,k)*z k else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : h=j
      · subst h
        simp [unit]
      · simp [unit,hh]
    _ = _ := by simp

omit [DecidableEq J] in
theorem eval_first_third (F : I × J × C → K) (i : I) (y : J → K) (k : C) :
    eval3 F (unit i) y (unit k) = ∑ j, F (i,j,k)*y j := by
  rw [eval_first]
  apply Finset.sum_congr rfl
  intro j _
  simp [unit,mul_ite]

theorem eval_basis (F : I × J × C → K) (i : I) (j : J) (k : C) :
    eval3 F (unit i) (unit j) (unit k)=F (i,j,k) := by
  rw [eval_first_second]
  simp [unit,mul_ite]

omit [DecidableEq I] [DecidableEq J] [DecidableEq C] in
theorem eval_add_first (F : I × J × C → K) (u v : I → K) (y : J → K) (z : C → K) :
    eval3 F (u+v) y z=eval3 F u y z+eval3 F v y z := by
  unfold eval3
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.add_apply]
  ring

end Basis

variable {G C D : Type} [Fintype G] [DecidableEq G]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The first dimension is 2*card G, the reserve has card C=card G-1,
and the number of old points is card G*card D. Extra points number
2*card G. The exact cardinality equality is encoded by e. -/
theorem even_border
    (e : ∀ i : Slice G, ReservedBorder.Other i ≃ ReservedBorder.Coeff C) :
    TensorBorderGlue.BorderWitness (A:=Slice G) (B:=Old C D) (H:=Fin 2)
      (R:=G × D) (S:=Slice G) := by
  classical
  obtain ⟨t,Y₀,Z₀,h⟩ := even_conormal (D:=D) e
  let E : BorderNormalForm.Axis (Old C D) ≃ TensorBorderGlue.Axis (Old C D) (Fin 2) :=
    Equiv.sumComm _ _
  let X : TensorBorderGlue.Pt (G×D) (Slice G) → Slice G → ℂ := fun p =>
    match p with
    | .inl (g,_) => unit (g,0)+unit (g,1)
    | .inr i => unit i
  let Y : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)
  let Z : TensorBorderGlue.Pt (G×D) (Slice G) → TensorBorderGlue.Axis (Old C D) (Fin 2) → ℂ :=
    fun p => match p with
    | .inl (_,d) => unit (.inl (.inr d))
    | .inr i => fun j => BorderNormalForm.point (t i) (Z₀ i) (E.symm j)
  apply TensorBorderDuality.border_witness_of_conormal_zero X Y Z
  · rintro ⟨g,d⟩ j
    simp [Y,unit]
  · rintro ⟨g,d⟩ j
    simp [Z,unit]
  · intro f hOld hcon
    rcases hcon with ⟨hRad,hL,hR⟩
    let F : Slice G → BorderNormalForm.Axis (Old C D) →
        BorderNormalForm.Axis (Old C D) → ℂ := fun i j k => f (i,E j,E k)
    have hO (i : Slice G) (j k : Old C D) : F i (.inr j) (.inr k)=0 := by
      exact hOld i j k
    have hleft (i : Slice G) (j : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.leftArm (F i) (BorderNormalForm.point (t i) (Z₀ i)) j=0 := by
      have H := hL (.inr i) (unit (E j))
      change eval3 f (unit i) (unit (E j))
        (fun k => BorderNormalForm.point (t i) (Z₀ i) (E.symm k))=0 at H
      rw [eval_first_second] at H
      unfold BorderNormalForm.leftArm
      have hs := E.sum_comp (fun k => f (i,E j,k)*
        BorderNormalForm.point (t i) (Z₀ i) (E.symm k))
      simpa [F] using hs.trans H
    have hright (i : Slice G) (k : BorderNormalForm.Axis (Old C D)) :
        BorderNormalForm.rightArm (F i) (BorderNormalForm.point (t i) (Y₀ i)) k=0 := by
      have H := hR (.inr i) (unit (E k))
      change eval3 f (unit i)
        (fun j => BorderNormalForm.point (t i) (Y₀ i) (E.symm j)) (unit (E k))=0 at H
      rw [eval_first_third] at H
      unfold BorderNormalForm.rightArm
      have hs := E.sum_comp (fun j => f (i,j,E k)*
        BorderNormalForm.point (t i) (Y₀ i) (E.symm j))
      simpa [F] using hs.trans H
    have hrad (i j : Slice G) :
        BorderNormalForm.eval (F i) (BorderNormalForm.point (t j) (Y₀ j))
          (BorderNormalForm.point (t j) (Z₀ j))=0 := by
      have H := hRad (.inr j) (unit i)
      change eval3 f (unit i)
        (fun b => BorderNormalForm.point (t j) (Y₀ j) (E.symm b))
        (fun c => BorderNormalForm.point (t j) (Z₀ j) (E.symm c))=0 at H
      rw [eval_first] at H
      unfold BorderNormalForm.eval
      calc
        _ = ∑ b : BorderNormalForm.Axis (Old C D), ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,E b,c)*BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c) := by
          apply Finset.sum_congr rfl
          intro b _
          simpa [F] using E.sum_comp (fun c => f (i,E b,c)*
            BorderNormalForm.point (t j) (Y₀ j) b*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
        _ = 0 := by
          have hs := E.sum_comp (fun b => ∑ c : TensorBorderGlue.Axis (Old C D) (Fin 2),
            f (i,b,c)*BorderNormalForm.point (t j) (Y₀ j) (E.symm b)*
            BorderNormalForm.point (t j) (Z₀ j) (E.symm c))
          simpa using hs.trans H
    have hp (g : G) (d : D) (j : Fin 2) :
        F (g,0) (.inl j) (.inr (.inr d))+
        F (g,1) (.inl j) (.inr (.inr d))=0 := by
      have H := hL (.inl (g,d)) (unit (.inr j))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inr j)) (unit (.inl (.inr d)))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hq (g : G) (d : D) (k : Fin 2) :
        F (g,0) (.inr (.inr d)) (.inl k)+
        F (g,1) (.inr (.inr d)) (.inl k)=0 := by
      have H := hR (.inl (g,d)) (unit (.inr k))
      change eval3 f (unit (g,0)+unit (g,1)) (unit (.inl (.inr d))) (unit (.inr k))=0 at H
      rw [eval_add_first,eval_basis,eval_basis] at H
      exact H
    have hF := h F hO hleft hright hrad hp hq
    funext q
    obtain ⟨i,j,k⟩ := q
    have H := congrFun (congrFun (congrFun hF i) (E.symm j)) (E.symm k)
    simpa [F] using H

#print axioms even_border

end ResearchVerification.Friedland.EvenBorderWitness
