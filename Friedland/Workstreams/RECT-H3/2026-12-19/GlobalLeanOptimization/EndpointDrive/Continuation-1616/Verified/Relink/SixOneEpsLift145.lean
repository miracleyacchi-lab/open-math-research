import SixOneClusterCommonLift141
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Lift ε after the common cluster parameter. A derivative column is
an actual weighted combination of the affine pivot columns, minus an
actual ordinary correction, divided by ε. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Polynomial Matrix
noncomputable section
variable {F K I J D : Type*} [Field F] [Fintype I] [Fintype J] [Fintype D]

def epsActual (O : Matrix K I F) (B P : Matrix K J F) (ε : F) :
    Matrix K (I ⊕ J) F := Matrix.fromCols O (B + ε • P)

def epsCandidate (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F) :
    Matrix K (I ⊕ J ⊕ D) (Polynomial F) :=
  Matrix.fromCols (O.map (C : F →+* Polynomial F))
    (Matrix.fromCols (B.map (C : F →+* Polynomial F) + (X : Polynomial F) • P.map (C : F →+* Polynomial F))
      ((P*W).map (C : F →+* Polynomial F)))

omit [Fintype I] [Fintype D] in
theorem epsCandidate_eval (O : Matrix K I F) (B P : Matrix K J F)
    (W : Matrix J D F) (ε : F) :
    (epsCandidate O B P W).map (evalRingHom ε) =
      Matrix.fromCols O (Matrix.fromCols (B+ε • P) (P*W)) := by
  ext i j
  rcases j with j|j|j
  · exact eval_C
  · change (C (B i j)+X*C (P i j)).eval ε=B i j+ε*P i j
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
  · exact eval_C

theorem epsCandidate_zero_surj
    {V : Type*} [AddCommGroup V] [Module F V]
    (Q : (K→F) →ₗ[F] V)
    (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F)
    (hker : ∀ x : K→F,Q x=0 → ∃ y,(epsActual O B P 0).mulVec y=x)
    (hproj : Function.Surjective (fun t => Q ((Matrix.fromCols O (P*W)).mulVec t))) :
    Function.Surjective ((epsCandidate O B P W).map (evalRingHom 0)).mulVec := by
  intro x
  obtain ⟨t,ht⟩ := hproj (Q x)
  let o := t ∘ Sum.inl
  let d := t ∘ Sum.inr
  have hd : Q (O.mulVec o+(P*W).mulVec d)=Q x := by
    change Q ((Matrix.fromCols O (P*W)).mulVec t)=Q x at ht
    rwa [Matrix.fromCols_mulVec] at ht
  have hzero : Q (x-(O.mulVec o+(P*W).mulVec d))=0 := by
    rw [map_sub,hd,sub_self]
  obtain ⟨y,hy⟩ := hker _ hzero
  rw [epsCandidate_eval]
  refine ⟨Sum.elim ((y ∘ Sum.inl)+o) (Sum.elim (y ∘ Sum.inr) d),?_⟩
  rw [Matrix.fromCols_mulVec_sumElim,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_add]
  have hy' : O.mulVec (y ∘ Sum.inl)+(B+(0:F) • P).mulVec (y ∘ Sum.inr) =
      x-(O.mulVec o+(P*W).mulVec d) := by
    simpa only [epsActual,Matrix.fromCols_mulVec] using hy
  calc
    _ = (O.mulVec (y ∘ Sum.inl)+(B+(0:F) • P).mulVec (y ∘ Sum.inr))+
          (O.mulVec o+(P*W).mulVec d) := by ac_rfl
    _ = x := by rw [hy',sub_add_cancel]

/-- The affine candidate has the same image as the actual bank at every
nonzero ε, provided each weighted full component has an ordinary
correction in the same fixed family. -/
theorem epsCandidate_to_actual (O : Matrix K I F) (B P : Matrix K J F)
    (W : Matrix J D F) (R : Matrix I D F) (hR : O*R=B*W)
    {ε : F} (he : ε≠0)
    (hfull : Function.Surjective ((epsCandidate O B P W).map (evalRingHom ε)).mulVec) :
    Function.Surjective (epsActual O B P ε).mulVec := by
  intro x
  rw [epsCandidate_eval] at hfull
  obtain ⟨y,hy⟩ := hfull x
  rw [Matrix.fromCols_mulVec,Matrix.fromCols_mulVec] at hy
  let o (i : I) := y (Sum.inl i)
  let b (j : J) := y (Sum.inr (Sum.inl j))
  let d (j : D) := y (Sum.inr (Sum.inr j))
  let u := Sum.elim (o-ε⁻¹ • R.mulVec d) (b+ε⁻¹ • W.mulVec d)
  have hBW : B.mulVec (W.mulVec d)=O.mulVec (R.mulVec d) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hR]
  have hrow :
      (B+ε • P).mulVec (ε⁻¹ • W.mulVec d) =
        ε⁻¹ • O.mulVec (R.mulVec d)+(P*W).mulVec d := by
    rw [Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,hBW,
      smul_smul,inv_mul_cancel₀ he,one_smul]
    congr 1
    exact Matrix.mulVec_mulVec d P W
  refine ⟨u,?_⟩
  rw [epsActual,Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_add,hrow]
  have hc :
      O.mulVec o-ε⁻¹ • O.mulVec (R.mulVec d) +
        ((B+ε • P).mulVec b+(ε⁻¹ • O.mulVec (R.mulVec d)+(P*W).mulVec d)) =
      O.mulVec o+((B+ε • P).mulVec b+(P*W).mulVec d) := by abel
  rw [hc]
  exact hy

variable [Infinite F] [Fintype K]

/-- Genuine ε-lift from (i) coverage of the removed third subspace by
ordinary plus full pivot columns and (ii) the common residual receiver
surjection. The output is the actual middle-quotient bank. -/
theorem eps_lift_from_common_receivers
    {V : Type*} [AddCommGroup V] [Module F V]
    (Q : (K→F) →ₗ[F] V)
    (O : Matrix K I F) (B P : Matrix K J F) (W : Matrix J D F)
    (R : Matrix I D F) (hR : O*R=B*W)
    (hker : ∀ x : K→F,Q x=0 → ∃ y,(epsActual O B P 0).mulVec y=x)
    (hproj : Function.Surjective (fun t => Q ((Matrix.fromCols O (P*W)).mulVec t))) :
    ∃ ε : F,ε≠0 ∧ Function.Surjective (epsActual O B P ε).mulVec := by
  let Cands : Unit → Matrix K (I ⊕ J ⊕ D) (Polynomial F) :=
    fun _ => epsCandidate O B P W
  have h0 : ∀ t : Unit,Function.Surjective ((Cands t).map (evalRingHom 0)).mulVec :=
    fun _ => epsCandidate_zero_surj Q O B P W hker hproj
  obtain ⟨ε,he,_,hh⟩ := common_cluster_lift Cands h0 1 (by simp)
  exact ⟨ε,he,epsCandidate_to_actual O B P W R hR he (hh ())⟩

#print axioms epsCandidate_zero_surj
#print axioms epsCandidate_to_actual
#print axioms eps_lift_from_common_receivers
end
end RectangularH3.FirstAxes.SixOne
