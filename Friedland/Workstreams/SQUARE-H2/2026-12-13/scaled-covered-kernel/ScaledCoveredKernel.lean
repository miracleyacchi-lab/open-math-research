import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionLiteralParameterGlue

/-! Exact diagonal actions on the literal supported factor family.
All coefficients are in an arbitrary field. The mixed marks remain
fixed, and their eigenvector conditions are stated explicitly.
The original local matrix, not a surrogate tensor, is used throughout.
-/
namespace ResearchVerification.Friedland.SquareH2.ScaledCoveredKernel

open Matrix LiteralParameterGlue
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ}

structure Weights (K : Type) (a q h k : ℕ) where
  x : Fin q → Fin a → K
  y : Fin q → LA h → K
  z : Fin q → LA h → K
  mx : Fin q → Fin k → K
  my : Fin q → Fin k → K
  mz : Fin q → Fin k → K

def EigenMarks (D : Data K a q h k) (W : Weights K a q h k) : Prop :=
  (∀ b t i,W.x b i*D.x (.inr t) i=W.mx b t*D.x (.inr t) i) ∧
  (∀ (b : Fin q) (t : Fin k) (j : Fin h), W.y b (.inr j)*D.y (.inr t) (.inr j)=
    W.my b t*D.y (.inr t) (.inr j)) ∧
  (∀ (b : Fin q) (t : Fin k) (j : Fin h), W.z b (.inr j)*D.z (.inr t) (.inr j)=
    W.mz b t*D.z (.inr t) (.inr j))

def scaled (D : Data K a q h k) (W : Weights K a q h k) :
    Data K a q h k where
  x := fun t i => match t with
    | .inl (b,t) => W.x b i*D.x (.inl (b,t)) i
    | .inr t => D.x (.inr t) i
  y := fun t j => match t with
    | .inl (b,t) => W.y b j*D.y (.inl (b,t)) j
    | .inr t => D.y (.inr t) j
  z := fun t j => match t with
    | .inl (b,t) => W.z b j*D.z (.inl (b,t)) j
    | .inr t => D.z (.inr t) j

def columnWeight (W : Weights K a q h k) (b : Fin q) (r : LR a h) : K :=
  W.x b r.1*W.y b r.2.1*W.z b r.2.2

def rowWeight (W : Weights K a q h k) (b : Fin q) : LE a h k → K
  | .inl (_, .inl i) => W.x b i
  | .inl (_, .inr (.inl j)) => W.y b j
  | .inl (_, .inr (.inr j)) => W.z b j
  | .inr (t,.inl j) => W.mx b t*W.y b (.inl j)*W.mz b t
  | .inr (t,.inr j) => W.mx b t*W.my b t*W.z b (.inl j)

theorem pure_y (D : Data K a q h k) (W : Weights K a q h k)
    (b : Fin q) (t : Fin a) (j : LA h) :
    Y (scaled D W) (.inl (b,t)) (axisAt b j)=
      W.y b j*Y D (.inl (b,t)) (axisAt b j) := by
  cases j <;> simp [Y,scaled,axisAt]

theorem pure_z (D : Data K a q h k) (W : Weights K a q h k)
    (b : Fin q) (t : Fin a) (j : LA h) :
    Z (scaled D W) (.inl (b,t)) (axisAt b j)=
      W.z b j*Z D (.inl (b,t)) (axisAt b j) := by
  cases j <;> simp [Z,scaled,axisAt]

theorem mixed_y (D : Data K a q h k) (W : Weights K a q h k)
    (b : Fin q) (t : Fin k) (j : LA h) :
    Y (scaled D W) (.inr t) (axisAt b j)=Y D (.inr t) (axisAt b j) := by
  cases j <;> rfl

theorem mixed_z (D : Data K a q h k) (W : Weights K a q h k)
    (b : Fin q) (t : Fin k) (j : LA h) :
    Z (scaled D W) (.inr t) (axisAt b j)=Z D (.inr t) (axisAt b j) := by
  cases j <;> rfl

theorem eigen_y (D : Data K a q h k) (W : Weights K a q h k)
    (H : EigenMarks D W) (b : Fin q) (t : Fin k) (j : LA h) :
    W.y b j*Y D (.inr t) (axisAt b j)=
      W.my b t*Y D (.inr t) (axisAt b j) := by
  cases j with
  | inl j => simp [Y,axisAt]
  | inr j => exact H.2.1 b t j

theorem eigen_z (D : Data K a q h k) (W : Weights K a q h k)
    (H : EigenMarks D W) (b : Fin q) (t : Fin k) (j : LA h) :
    W.z b j*Z D (.inr t) (axisAt b j)=
      W.mz b t*Z D (.inr t) (axisAt b j) := by
  cases j with
  | inl j => simp [Z,axisAt]
  | inr j => exact H.2.2 b t j

/-- Exact covariance without division: a row multiplier times the
new entry is the old entry times the column multiplier. -/
theorem entry_covariance (D : Data K a q h k) (W : Weights K a q h k)
    (H : EigenMarks D W) (b : Fin q) (r : LR a h) (l : LE a h k) :
    rowWeight W b l*
      entry (scaled D W) (r.1,axisAt b r.2.1,axisAt b r.2.2) (localEq b l)=
      entry D (r.1,axisAt b r.2.1,axisAt b r.2.2) (localEq b l)*columnWeight W b r := by
  rcases r with ⟨i,u,v⟩
  rcases l with ⟨t,j|j|j⟩|⟨t,j|j⟩
  · by_cases he : j=i
    · subst j
      simp only [localEq,entry,if_true,rowWeight,columnWeight,pure_y,pure_z]
      ring
    · simp [localEq,entry,he]
  · by_cases he : j=u
    · subst j
      simp only [localEq,entry,if_true,rowWeight,columnWeight,pure_z]
      change W.y b u*(W.x b i*D.x (.inl (b,t)) i*
        (W.z b v*Z D (.inl (b,t)) (axisAt b v)))=_
      unfold LiteralParameterGlue.X
      ring
    · have hn : axisAt b j ≠ axisAt b u := fun e => he (axisAt_injective b e)
      simp [localEq,entry,hn]
  · by_cases he : j=v
    · subst j
      simp only [localEq,entry,if_true,rowWeight,columnWeight,pure_y]
      change W.z b v*(W.x b i*D.x (.inl (b,t)) i*
        (W.y b u*Y D (.inl (b,t)) (axisAt b u)))=_
      unfold LiteralParameterGlue.X
      ring
    · have hn : axisAt b j ≠ axisAt b v := fun e => he (axisAt_injective b e)
      simp [localEq,entry,hn]
  · by_cases he : (Sum.inl j : LA h)=u
    · subst u
      simp only [localEq,entry,axisAt,if_true,rowWeight,columnWeight]
      change W.mx b t*W.y b (.inl j)*W.mz b t*
          (D.x (.inr t) i*Z (scaled D W) (.inr t) (axisAt b v))=
        (D.x (.inr t) i*Z D (.inr t) (axisAt b v))*
          (W.x b i*W.y b (.inl j)*W.z b v)
      rw [mixed_z]
      calc
        _ = (W.mx b t*D.x (.inr t) i)*W.y b (.inl j)*
            (W.mz b t*Z D (.inr t) (axisAt b v)) := by ring
        _ = _ := by rw [← H.1 b t i,← eigen_z D W H b t v]; ring
    · have hn : (Sum.inl (b,j) : Axis q h) ≠ axisAt b u :=
        fun e => he (axisAt_injective b e)
      simp [localEq,entry,hn]
  · by_cases he : (Sum.inl j : LA h)=v
    · subst v
      simp only [localEq,entry,axisAt,if_true,rowWeight,columnWeight]
      change W.mx b t*W.my b t*W.z b (.inl j)*
          (D.x (.inr t) i*Y (scaled D W) (.inr t) (axisAt b u))=
        (D.x (.inr t) i*Y D (.inr t) (axisAt b u))*
          (W.x b i*W.y b u*W.z b (.inl j))
      rw [mixed_y]
      calc
        _ = (W.mx b t*D.x (.inr t) i)*
            (W.my b t*Y D (.inr t) (axisAt b u))*W.z b (.inl j) := by ring
        _ = _ := by rw [← H.1 b t i,← eigen_y D W H b t u]; ring
    · have hn : (Sum.inl (b,j) : Axis q h) ≠ axisAt b v :=
        fun e => he (axisAt_injective b e)
      simp [localEq,entry,hn]

theorem local_covariance (D : Data K a q h k) (W : Weights K a q h k)
    (H : EigenMarks D W) (b : Fin q) (i : Fin (nl a h k))
    (j : Fin (nb a h+nc a h)) :
    rowWeight W b (leCode.symm i)*localMatrix (scaled D W) b i j=
      localMatrix D b i j*columnWeight W b (localCode j) :=
  entry_covariance D W H b (localCode j) (leCode.symm i)

/-- Only the necessary kernel implication is used. -/
theorem scaled_local_zero (D : Data K a q h k) (W : Weights K a q h k)
    (H : EigenMarks D W) (b : Fin q) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix (scaled D W) b).mulVec v=0) :
    (localMatrix D b).mulVec (fun j => columnWeight W b (localCode j)*v j)=0 := by
  funext i
  change (∑ j,localMatrix D b i j*(columnWeight W b (localCode j)*v j))=0
  calc
    _ = ∑ j,rowWeight W b (leCode.symm i)*(localMatrix (scaled D W) b i j*v j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← local_covariance D W H b i j]
      ring
    _ = rowWeight W b (leCode.symm i)*((localMatrix (scaled D W) b).mulVec v i) := by
      change (∑ j, rowWeight W b (leCode.symm i) *
          (localMatrix (scaled D W) b i j*v j)) =
        rowWeight W b (leCode.symm i) *
          (∑ j,localMatrix (scaled D W) b i j*v j)
      exact (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hv,Pi.zero_apply,mul_zero]

theorem core_fixed (D : Data K a q h k) (W : Weights K a q h k) :
    coreMatrix (scaled D W)=coreMatrix D := by
  ext i j
  rcases hj : crCode.symm j with ⟨x,y,z⟩
  rcases hi : ceCode.symm i with ⟨t,s|s|s⟩ <;>
    simp [coreMatrix,hi,coreAt,hj,coreEq,entry,LiteralParameterGlue.X,Y,Z,scaled]

def coreScale (W : Weights K a q h k) (b : Fin q) (j : Fin (nc a h)) : K :=
  columnWeight W b (localPartition (.inr (crCode.symm j)))

def borderScale (W : Weights K a q h k) (b : Fin q) (j : Fin (nb a h)) : K :=
  columnWeight W b (localPartition (.inl (brCode.symm j)))

theorem localVec_scale (W : Weights K a q h k) (b : Fin q)
    (v : Fin (nc a h) → K) (z : Fin (nb a h) → K) :
    (fun j => columnWeight W b (localCode j)*HeadCoreJointLift.localVec v z j)=
      HeadCoreJointLift.localVec (fun j => coreScale W b j*v j)
        (fun j => borderScale W b j*z j) := by
  funext j
  obtain ⟨u,rfl⟩ := (finSumFinEquiv : Fin (nb a h) ⊕ Fin (nc a h) ≃
    Fin (nb a h+nc a h)).surjective j
  rcases u with u|u <;>
    simp [localCode,HeadCoreJointLift.localVec,coreScale,borderScale]

/-- Factor every shared core vector through an actual core basis.
Only the local residual implications and the final stacked kernel
are needed; neither an exact residual rank nor a dense global
inverse is required. All matrices in this theorem come from D. -/
theorem joint_of_residual {N d : ℕ} (D : Data K a q h k)
    (W : Weights K a q h k) (H : EigenMarks D W)
    (B : Matrix (Fin (nc a h)) (Fin N) K)
    (S : Fin q → Matrix (Fin d) (Fin N) K)
    (weight : Fin q → Fin N → K)
    (hparam : ∀ v, (coreMatrix D).mulVec v=0 → ∃ w,v=B.mulVec w)
    (hcommute : ∀ b w,(fun j => coreScale W b j*(B.mulVec w j))=
      B.mulVec (fun j => weight b j*w j))
    (hlocal : ∀ b w z,(localMatrix D b).mulVec
      (HeadCoreJointLift.localVec (B.mulVec w) z)=0 → (S b).mulVec w=0)
    (hborder : ∀ b z,(localMatrix D b).mulVec (HeadCoreJointLift.localVec 0 z)=0 → z=0)
    (hstack : ∀ w : Fin N → K,(∀ b,(S b).mulVec (fun j => weight b j*w j)=0) → w=0)
    (hnonzero : ∀ b j,borderScale W b j≠0) :
    Function.Injective (jointMatrix (scaled D W)).mulVec := by
  intro f g hfg
  apply sub_eq_zero.mp
  let t := f-g
  have ht : (jointMatrix (scaled D W)).mulVec t=0 := by
    dsimp [t]
    rw [Matrix.mulVec_sub,hfg,sub_self]
  let v : Fin (nc a h) → K := fun j => t (.inl j)
  let z : Fin q → Fin (nb a h) → K := fun b j => t (.inr (b,j))
  have hc : (coreMatrix D).mulVec v=0 := by
    funext i
    have J := congrFun ht (.inl i)
    change (HeadCoreJointLift.joint (coreMatrix (scaled D W))
      (localMatrix (scaled D W))).mulVec t (.inl i)=0 at J
    rw [HeadCoreJointLift.core_apply,core_fixed] at J
    exact J
  have hl (b : Fin q) : (localMatrix (scaled D W) b).mulVec
      (HeadCoreJointLift.localVec v (z b))=0 := by
    funext i
    have J := congrFun ht (.inr (b,i))
    change (HeadCoreJointLift.joint (coreMatrix (scaled D W))
      (localMatrix (scaled D W))).mulVec t (.inr (b,i))=0 at J
    rw [HeadCoreJointLift.local_apply] at J
    exact J
  obtain ⟨w,hw⟩ := hparam v hc
  have hscaled (b : Fin q) : (localMatrix D b).mulVec
      (HeadCoreJointLift.localVec (fun j => coreScale W b j*v j)
        (fun j => borderScale W b j*z b j))=0 := by
    have J := scaled_local_zero D W H b _ (hl b)
    rwa [localVec_scale] at J
  have hS (b : Fin q) : (S b).mulVec (fun j => weight b j*w j)=0 := by
    have J := hscaled b
    rw [hw,hcommute] at J
    exact hlocal _ _ _ J
  have hw0 := hstack w hS
  have hv0 : v=0 := by rw [hw,hw0,Matrix.mulVec_zero]
  have hz0 (b : Fin q) : z b=0 := by
    have J := hscaled b
    rw [hv0] at J
    simp only [Pi.zero_apply,mul_zero] at J
    have J' := hborder b _ J
    funext j
    exact (mul_eq_zero.mp (congrFun J' j)).resolve_left (hnonzero b j)
  change t=0
  funext j
  rcases j with j|⟨b,j⟩
  · exact congrFun hv0 j
  · exact congrFun (hz0 b) j

#print axioms entry_covariance
#print axioms core_fixed
#print axioms joint_of_residual

end ResearchVerification.Friedland.SquareH2.ScaledCoveredKernel
