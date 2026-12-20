import SharedSpineSchubertSimultaneousPullback
import SharedSpineActualFreeNormalPoly

namespace RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial LinearMap

/-- Produce the ordinary Schubert guard in the *original* raw variable
ring, not in the auxiliary fixed-P specialization. The specialization
is consumed only once, to give the exact raw normal frame and its
nonzero value. The original ordinary pair-normal pivots are retained. -/
theorem actual_schubert_guard_of_physical_raw_reference
    {Z J p n q H : Type} [Fintype J] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype n] [Fintype H]
    {a b r : ℕ}
    (X : Fin r → Fin a → MvPolynomial Z ℂ) (Y : Fin r → Fin b → MvPolynomial Z ℂ)
    (s : J → Fin r)
    (er : J → p ⊕ n ≃ MarkPairArm a b r) (ec : J → p ⊕ q ≃ Fin a × Fin b)
    (C : Matrix H (Fin a × Fin b) ℂ)
    (G : MvPolynomial Z ℂ) (v₀ : Z → ℂ) (hG : eval v₀ G ≠ 0)
    (hRank : ∀ (v : Z → ℂ) i, eval v G ≠ 0 →
      (rawPairNormalConstraint (fun l j => eval v (X l j))
        (fun l j => eval v (Y l j)) (s i)).rank ≤ Fintype.card p)
    (hB : ∀ i,
      ((rawPairNormalConstraint (fun l j => eval v₀ (X l j))
        (fun l j => eval v₀ (Y l j)) (s i)).submatrix
          (fun j => er i (.inl j)) (fun j => ec i (.inl j))).det ≠ 0)
    (target : J → Matrix (p ⊕ q) q ℂ)
    (hinj : ∀ i, Function.Injective (target i).mulVec)
    (hT : ∀ i, LinearMap.range (target i).mulVecLin =
      LinearMap.ker ((rawPairNormalConstraint (fun l j => eval v₀ (X l j))
        (fun l j => eval v₀ (Y l j)) (s i)).submatrix (er i) (ec i)).mulVecLin)
    (Q : MvPolynomial (J × H × q) ℂ)
    (hQ : eval (fun t => (C.submatrix _root_.id (ec t.1) * target t.1) t.2.1 t.2.2) Q ≠ 0) :
    ∃ (GQ : MvPolynomial Z ℂ), GQ ≠ 0 ∧ ∀ v : Z → ℂ, eval v GQ ≠ 0 →
      eval v G ≠ 0 ∧ ∃ (A : J → Matrix (p ⊕ q) q ℂ),
      (∀ i, LinearMap.range (A i).mulVecLin =
        LinearMap.ker ((rawPairNormalConstraint (fun l j => eval v (X l j))
          (fun l j => eval v (Y l j)) (s i)).submatrix (er i) (ec i)).mulVecLin) ∧
      eval (fun t => (C.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let A (i : J) := rawPairNormalConstraint X Y (s i)
  let B (i : J) := (A i).submatrix (fun j => er i (.inl j)) (fun j => ec i (.inl j))
  let D (i : J) := (A i).submatrix (fun j => er i (.inl j)) (fun j => ec i (.inr j))
  let E (i : J) := (A i).submatrix (fun j => er i (.inr j)) (fun j => ec i (.inl j))
  let F (i : J) := (A i).submatrix (fun j => er i (.inr j)) (fun j => ec i (.inr j))
  let L (v : Z → ℂ) (i : J) :=
    (rawPairNormalConstraint (fun l j => eval v (X l j))
      (fun l j => eval v (Y l j)) (s i)).submatrix (er i) (ec i)
  have hM (v : Z → ℂ) (i : J) :
      (Matrix.fromBlocks (B i) (D i) (E i) (F i)).map (eval v) = L v i := by
    have hraw := rawPairNormalConstraint_map X Y (s i) (eval v)
    ext (k | k) (j | j) <;> exact congrFun (congrFun hraw (er i _)) (ec i _)
  have hB₀ (i : J) : ((B i).map (eval v₀)).det ≠ 0 := by
    have hraw := rawPairNormalConstraint_map X Y (s i) (eval v₀)
    have he : (B i).map (eval v₀) =
        (rawPairNormalConstraint (fun l j => eval v₀ (X l j))
          (fun l j => eval v₀ (Y l j)) (s i)).submatrix
          (fun j => er i (.inl j)) (fun j => ec i (.inl j)) := by
      ext j k
      exact congrFun (congrFun hraw (er i (.inl j))) (ec i (.inl k))
    exact he ▸ hB i
  have hRank₀ (i : J) (v : Z → ℂ) (hv : eval v G ≠ 0) :
      ((Matrix.fromBlocks (B i) (D i) (E i) (F i)).map (eval v)).rank ≤ Fintype.card p := by
    rw [hM]
    change ((rawPairNormalConstraint (fun l j => eval v (X l j))
      (fun l j => eval v (Y l j)) (s i)).submatrix (er i) (ec i)).rank ≤ _
    rw [Matrix.rank_submatrix]
    exact hRank v i hv
  choose N hn hread using fun i =>
    actual_normal_fixed_pivot_polynomial_frame (B i) (D i) (E i) (F i)
      (fun v => eval v G ≠ 0) (hRank₀ i) v₀ hG (hB₀ i) (target i) (hinj i)
      (by rw [hM]; exact hT i)
  let S (i : J) := (C.submatrix _root_.id (ec i)).map MvPolynomial.C * N i
  have hS (v : Z → ℂ) (i : J) : (S i).map (eval v) =
      C.submatrix _root_.id (ec i) * (N i).map (eval v) := by
    unfold S
    rw [Matrix.map_mul]
    congr 1
    ext j k
    simp only [Matrix.map_apply, MvPolynomial.eval_C]
  let Q₀ := aeval (fun t => S t.1 t.2.1 t.2.2) Q
  have hq (v : Z → ℂ) : eval v Q₀ =
      eval (fun t => (C.submatrix _root_.id (ec t.1) * (N t.1).map (eval v)) t.2.1 t.2.2) Q := by
    change aeval v (aeval (fun t => S t.1 t.2.1 t.2.2) Q) =
      aeval (fun t : J × H × q => (C.submatrix _root_.id (ec t.1) * (N t.1).map (eval v)) t.2.1 t.2.2) Q
    have he : (fun t : J × H × q => aeval v (S t.1 t.2.1 t.2.2)) =
        (fun t => (C.submatrix _root_.id (ec t.1) * (N t.1).map (eval v)) t.2.1 t.2.2) := by
      funext t
      exact congrFun (congrFun (hS v t.1) t.2.1) t.2.2
    rw [comp_aeval_apply,he]
  have hq0 : eval v₀ Q₀ ≠ 0 := by simpa only [hq,hn] using hQ
  have hh (v : Z → ℂ) (i : J) : eval v (B i).det = ((B i).map (eval v)).det :=
    (eval v).map_det _
  have hprod : eval v₀ (G*(Q₀*∏ i, (B i).det)) ≠ 0 := by
    simp only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,hh]
    exact ⟨hG,hq0,hB₀⟩
  refine ⟨G*(Q₀*∏ i, (B i).det),fun h => hprod (by rw [h,map_zero]),?_⟩
  intro v hv
  have H : eval v G ≠ 0 ∧ eval v Q₀ ≠ 0 ∧ ∀ i, ((B i).map (eval v)).det ≠ 0 := by
    simpa only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,hh] using hv
  refine ⟨H.1,fun i => (N i).map (eval v),fun i => ?_,hq v ▸ H.2.1⟩
  simpa only [hM] using hread i v H.1 (H.2.2 i)

#print axioms actual_schubert_guard_of_physical_raw_reference
end RectangularH3.SharedSpine.Literal
