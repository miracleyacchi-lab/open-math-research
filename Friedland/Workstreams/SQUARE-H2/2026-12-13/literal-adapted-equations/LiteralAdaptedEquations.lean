import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionLiteralParameterGlue

/-! Derive the actual pure and mixed equations used by adapted-factor-border
from the literal local matrix. No rank claim about an independently
constructed matrix is assumed. Only necessary equations are used.
-/
namespace ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations

open Matrix LiteralParameterGlue
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ}

abbrev Form (K : Type) (a h : ℕ) := Fin a → LA h → LA h → K

def formOf (v : Fin (nb a h+nc a h) → K) : Form K a h :=
  fun i j l => v (localCode.symm (i,j,l))

def pairEval {J L : Type} [Fintype J] [Fintype L]
    (F : J → L → K) (y : J → K) (z : L → K) : K :=
  ∑ j : J,y j*(∑ l : L,F j l*z l)

def pureY (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.y (.inl (b,p))

def pureZ (D : Data K a q h k) (b : Fin q) (p : Fin a) : LA h → K :=
  D.z (.inl (b,p))

def markY (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.y (.inr t) (.inr j)

def markZ (D : Data K a q h k) (t : Fin k) : LA h → K
  | .inl _ => 0
  | .inr j => D.z (.inr t) (.inr j)

theorem y_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Y D (.inl (b,p)) (axisAt b j)=pureY D b p j := by
  cases j <;> simp [Y,axisAt,pureY]

theorem z_pure (D : Data K a q h k) (b : Fin q) (p : Fin a) (j : LA h) :
    Z D (.inl (b,p)) (axisAt b j)=pureZ D b p j := by
  cases j <;> simp [Z,axisAt,pureZ]

theorem y_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Y D (.inr t) (axisAt b j)=markY D t j := by
  cases j <;> rfl

theorem z_mark (D : Data K a q h k) (b : Fin q) (t : Fin k) (j : LA h) :
    Z D (.inr t) (axisAt b j)=markZ D t j := by
  cases j <;> rfl

theorem row_zero (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (l : LE a h k) :
    (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
      entry D (i,axisAt b j,axisAt b u) (localEq b l)*formOf v i j u)=0 := by
  have H := congrFun hv (leCode l)
  change (∑ i : Fin (nb a h+nc a h),
    entry D (localAt b i) (localEq b (leCode.symm (leCode l)))*v i)=0 at H
  rw [Equiv.symm_apply_apply] at H
  rw [← localCode.symm.sum_comp (fun i =>
    entry D (localAt b i) (localEq b l)*v i)] at H
  simpa only [localAt,Equiv.apply_symm_apply,formOf,Fintype.sum_prod_type] using H

def firstMatrix (D : Data K a q h k) (b : Fin q) : Matrix (Fin a) (Fin a) K :=
  fun p i => D.x (.inl (b,p)) i

def transformed (D : Data K a q h k) (b : Fin q) (G : Form K a h) :
    Form K a h :=
  fun p j l => ∑ i : Fin a,firstMatrix D b p i*G i j l

theorem radial_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p i : Fin a) :
    pairEval (formOf v i) (pureY D b p) (pureZ D b p)=0 := by
  have H := row_zero D b v hv (.inl (p,.inl i))
  simp only [localEq,entry,y_pure,z_pure,ite_mul,zero_mul,
    Finset.sum_ite_irrel] at H
  -- The remaining equality is a scalar product in a different order.
  have H' : (∑ j : LA h,∑ l : LA h,
      pureY D b p j*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold pairEval
  simp only [Finset.mul_sum]
  calc
    _ = ∑ j : LA h,∑ l : LA h,
        pureY D b p j*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'

/-- A literal long-arm row; no quotient coordinates have been introduced yet. -/
theorem y_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (j : LA h) :
    (∑ l : LA h,transformed D b (formOf v) p j l*pureZ D b p l)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inl j)))
  simp only [localEq,entry,z_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul,Finset.sum_ite_irrel] at H
  have H' : (∑ i : Fin a,∑ l : LA h,
      D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ l : LA h,
        D.x (.inl (b,p)) i*pureZ D b p l*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = 0 := H'

theorem z_arm (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p : Fin a) (l : LA h) :
    (∑ j : LA h,transformed D b (formOf v) p j l*pureY D b p j)=0 := by
  have H := row_zero D b v hv (.inl (p,.inr (.inr l)))
  simp only [localEq,entry,y_pure,LiteralParameterGlue.X,
    (axisAt_injective b).eq_iff,ite_mul,zero_mul] at H
  have H' : (∑ i : Fin a,∑ j : LA h,
      D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l)=0 := by
    simpa [Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ] using H
  unfold transformed firstMatrix
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin a,∑ j : LA h,
        D.x (.inl (b,p)) i*pureY D b p j*formOf v i j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := H'

theorem radial_transformed (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (p t : Fin a) :
    pairEval (transformed D b (formOf v) p) (pureY D b t) (pureZ D b t)=0 := by
  calc
    _ = ∑ i : Fin a,firstMatrix D b p i*
        pairEval (formOf v i) (pureY D b t) (pureZ D b t) := by
      simp only [pairEval,transformed,Finset.sum_mul,Finset.mul_sum]
      calc
        _ = ∑ j : LA h,∑ i : Fin a,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = ∑ i : Fin a,∑ j : LA h,∑ l : LA h,
            pureY D b t j*(firstMatrix D b p i*formOf v i j l*pureZ D b t l) := by
          rw [Finset.sum_comm]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro l _
          ring
    _ = 0 := by simp [radial_original D b v hv]

/-- Fixed marks have coordinate first factors in every retained profile. -/
def CoordinateMarks (D : Data K a q h k) (e : Fin k → Fin a) : Prop :=
  ∀ t i,D.x (.inr t) i=if i=e t then 1 else 0

theorem mixed_y_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (j : Fin 2) :
    (∑ l : LA h,formOf v (e t) (.inl j) l*markZ D t l)=0 := by
  have H := row_zero D b v hv (.inr (t,.inl j))
  change (∑ i : Fin a,∑ u : LA h,∑ l : LA h,
    (if axisAt b (.inl j)=axisAt b u then
      D.x (.inr t) i*Z D (.inr t) (axisAt b l) else 0)*formOf v i u l)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,z_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ l : LA h,markZ D t l*formOf v (e t) (.inl j) l)=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'

theorem mixed_z_original (D : Data K a q h k) (b : Fin q)
    (v : Fin (nb a h+nc a h) → K) (hv : (localMatrix D b).mulVec v=0)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (t : Fin k) (l : Fin 2) :
    (∑ j : LA h,formOf v (e t) j (.inl l)*markY D t j)=0 := by
  have H := row_zero D b v hv (.inr (t,.inr l))
  change (∑ i : Fin a,∑ j : LA h,∑ u : LA h,
    (if axisAt b (.inl l)=axisAt b u then
      D.x (.inr t) i*Y D (.inr t) (axisAt b j) else 0)*formOf v i j u)=0 at H
  have hc (i : Fin a) : D.x (.inr t) i=if i=e t then 1 else 0 := he t i
  simp only [(axisAt_injective b).eq_iff,y_mark,ite_mul,zero_mul] at H
  simp_rw [hc] at H
  have H' : (∑ j : LA h,markY D t j*formOf v (e t) j (.inl l))=0 := by
    simpa [Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_mul] using H
  simpa only [mul_comm] using H'

/-- The retained checked inverse is a left inverse of the actual
first-factor matrix. The original form is recovered slice by slice. -/
theorem restore (D : Data K a q h k) (b : Fin q) (G : Form K a h)
    (U : Matrix (Fin a) (Fin a) K) (hU : U*firstMatrix D b=1)
    (i : Fin a) (j l : LA h) :
    G i j l=∑ p : Fin a,U i p*transformed D b G p j l := by
  let g : Fin a → K := fun t => G t j l
  have H : U.mulVec ((firstMatrix D b).mulVec g)=g := by
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  exact (congrFun H i).symm

omit [Field K] in
/-- The actual shared core is unchanged by the coordinate partition. -/
theorem form_core (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (i : Fin a) (j l : Fin h) :
    formOf (HeadCoreJointLift.localVec v z) i (.inr j) (.inr l)=
      v (crCode (i,j,l)) := by
  have H : localCode (finSumFinEquiv (.inr (crCode (i,j,l))))=
      (i,.inr j,.inr l) := by
    simp [localCode,localPartition]
  unfold formOf
  rw [← H,Equiv.symm_apply_apply]
  simp [HeadCoreJointLift.localVec]

#print axioms row_zero
#print axioms radial_transformed
#print axioms y_arm
#print axioms z_arm
#print axioms mixed_y_original
#print axioms mixed_z_original
#print axioms restore
#print axioms form_core

end ResearchVerification.Friedland.SquareH2.LiteralAdaptedEquations
