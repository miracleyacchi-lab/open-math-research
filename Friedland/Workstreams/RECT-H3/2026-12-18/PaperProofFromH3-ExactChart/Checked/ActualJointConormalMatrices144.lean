import ActualConormalTests144
import FortyEightRowMinor

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c : ℕ}

abbrev JointVars144 (r a b c : ℕ) := Marks r a b c ⊕ TensorIndex a b c

/-- The common support is the image of the contraction C → A*⊗B*. -/
def supportMatrix144 (T : TensorIndex a b c → ℂ) : Matrix (Fin a × Fin b) (Fin c) ℂ :=
  fun (i,j) k => T (i,j,k)

def jointSupport144 (r a b c : ℕ) :
    Matrix (Fin a × Fin b) (Fin c) (MvPolynomial (JointVars144 r a b c) ℂ) :=
  fun (i,j) k => X (.inr (i,j,k))

def jointHessBlock144 (t : Fin r) :
    Matrix (PairIndex a b ⊕ Fin c) (PairIndex a b ⊕ Fin c)
      (MvPolynomial (JointVars144 r a b c) ℂ) :=
  fun q p => ∑ i : TensorIndex a b c,
    rename Sum.inl (pderiv (place t q) (rawJac r a b c i (t,order p))) * X (.inr i)

def jointPairEval144 (t : Fin r) :
    Matrix (Fin c) (PairIndex a b) (MvPolynomial (JointVars144 r a b c) ℂ) :=
  (jointHessBlock144 t).submatrix Sum.inr Sum.inl

theorem jointSupport_eval144 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) :
    (jointSupport144 r a b c).map (eval (Sum.elim z T)) = supportMatrix144 T := by
  ext ij k
  obtain ⟨i,j⟩ := ij
  exact eval_X _

theorem jointHessBlock_eval144 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (t : Fin r) :
    (jointHessBlock144 t).map (eval (Sum.elim z T)) = block z T t := by
  ext q p
  rw [Matrix.map_apply]
  unfold jointHessBlock144
  simp only [map_sum,map_mul,eval_rename,eval_X]
  have hz : (Sum.elim z T ∘ (Sum.inl : Marks r a b c → JointVars144 r a b c)) = z := rfl
  rw [hz]
  have he := contracted_entry z T t t q p
  rw [if_pos rfl] at he
  exact he

theorem jointPairEval_eval144 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (t : Fin r) :
    (jointPairEval144 t).map (eval (Sum.elim z T)) = pairD z T t := by
  ext k q
  exact congrFun (congrFun (jointHessBlock_eval144 z T t) (.inr k)) (.inl q)

theorem oneRankTest144 {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial (JointVars144 r a b c) ℂ))
    (z : Marks r a b c → ℂ) (u : TensorIndex a b c → ℂ)
    (d : ℕ) (h : d ≤ (A.map (eval (Sum.elim z u))).rank) :
    ∃ f : MvPolynomial (JointVars144 r a b c) ℂ,
      eval (Sum.elim z u) f ≠ 0 ∧
      ∀ (x : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ),
      eval (Sum.elim x v) f ≠ 0 → d ≤ (A.map (eval (Sum.elim x v))).rank := by
  classical
  have hh : d ≤ finrank ℂ (span ℂ (Set.range (A.map (eval (Sum.elim z u))).col)) := by
    simpa only [Matrix.rank_eq_finrank_span_cols] using h
  obtain ⟨p,q,hq⟩ := (minor_rank_iff _).mp hh
  let f := (A.submatrix p q).det
  have ev (x : Marks r a b c → ℂ) (v : TensorIndex a b c → ℂ) :
      eval (Sum.elim x v) f = ((A.map (eval (Sum.elim x v))).submatrix p q).det := by
    exact RingHom.map_det (eval (Sum.elim x v)) (A.submatrix p q)
  refine ⟨f,(ev z u).symm ▸ hq,fun x v hv => ?_⟩
  rw [ev] at hv
  simpa only [Matrix.rank_eq_finrank_span_cols] using
    (minor_rank_iff (A.map (eval (Sum.elim x v)))).mpr ⟨p,q,hv⟩

#print axioms jointHessBlock_eval144
#print axioms oneRankTest144
end
end RectangularH3.FortyEight.Mixed
