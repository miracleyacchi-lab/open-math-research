import SharedSpineActualOutsideFromCurves
import SharedSpineActualRawNormalRankLower

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- The static support restriction on the original marked pair and the
same constant chart tests; exact evaluation of the moving restriction. -/
noncomputable def actual_static_support_restriction {I : Type*} {a b c : ℕ}
    (N : RawIndex a b c → ℂ) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (ρ : I → Vel a b) : Matrix I (Fin c) ℂ :=
  fun i k => ∑ p : Fin a, ∑ q : Fin b, N (p,q,k) *
    pairD x (ρ i).1 y (ρ i).2 p q

theorem actual_support_restriction_eval {I : Type*} {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (x : Fin a → ℂ) (y : Fin b → ℂ) (η : Vel a b)
    (ρ : I → Vel a b) (t : ℂ) :
    (original_support_restrict_rows N x y η ρ).map (Polynomial.evalRingHom t) =
      actual_static_support_restriction (fun i => (N i).eval t)
        (fun i => (pencilValue (x i) (η.1 i)).eval t)
        (fun j => (pencilValue (y j) (η.2 j)).eval t) ρ := by
  ext i k
  simp [original_support_restrict_rows,actual_static_support_restriction,pairD,Polynomial.eval_finsetSum]

/-- Supplies the common radical's local curve regularity from the
genuine joint raw rank-maximal state. The only remaining maxima and
pivots are for literal matrices at the selected original base. -/
theorem actual_support_curves_regular_of_joint_raw_maxima
    {a b c r : ℕ} {k n q : Type*} [Fintype k] [DecidableEq k] [Fintype q]
    {I : Fin r → Type}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N₀ : RawIndex a b c → ℂ)
    (bU : ∀ i, Basis (I i) ℂ (rawPairZeroChart (pa i) (pb i))) (w₀ : ℕ)
    (er : k ⊕ n ≃ RawArm a b c r) (ec : k ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card k)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = Fintype.card k →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N₀)))
    (hMaxW : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ), (∀ i, x' i (pa i) ≠ 0) → (∀ i, y' i (pb i) ≠ 0) →
      (originalNormalMatrix x' y' z').rank = Fintype.card k →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) = finrank ℂ (LinearMap.range (rawNormal N₀)) →
        ∀ i, (actual_static_support_restriction N (x' i) (y' i)
          (fun j => (bU i j).val)).rank ≤ w₀)
    (hLocal : ∀ i : Fin r,
      ∃ (n q : Type) (_ : Fintype q) (eR : Fin w₀ ⊕ n ≃ I i) (eC : Fin w₀ ⊕ q ≃ Fin c),
        ((actual_static_support_restriction N₀ (x i) (y i) (fun j => (bU i j).val)).submatrix
          (fun j => eR (.inl j)) (fun j => eC (.inl j))).det ≠ 0) :
    actual_support_restrictions_regular_along_curves x y z pa pb bU N₀ w₀ := by
  classical
  intro ρ w N hN hN0 i
  let E₀ := actual_all_mark_normal_pencil x y z (fun j => (ρ j).val) w
  let x' (t : ℂ) (i : Fin r) (j : Fin a) := (pencilValue (x i j) ((ρ i).val.1 j)).eval t
  let y' (t : ℂ) (i : Fin r) (j : Fin b) := (pencilValue (y i j) ((ρ i).val.2 j)).eval t
  let z' (t : ℂ) (i : Fin r) (j : Fin c) := (pencilValue (z i j) (w i j)).eval t
  let N' (t : ℂ) (I : RawIndex a b c) := (N I).eval t
  have hE (t : ℂ) : E₀.map (Polynomial.evalRingHom t) = originalNormalMatrix (x' t) (y' t) (z' t) :=
    originalNormal_eval _ _ _ t
  have hx' (t : ℂ) (i : Fin r) : x' t i (pa i) ≠ 0 := by
    have h : (ρ i).val.1 (pa i) = 0 := (ρ i).property.1
    simpa [x',pencilValue,h] using hx i
  have hy' (t : ℂ) (i : Fin r) : y' t i (pb i) ≠ 0 := by
    have h : (ρ i).val.2 (pb i) = 0 := (ρ i).property.2
    simpa [y',pencilValue,h] using hy i
  have hN' (t : ℂ) : originalNormalMatrix (x' t) (y' t) (z' t) *ᵥ N' t = 0 := by
    rw [← hE]
    funext j
    have h := congrArg (fun p : ℂ[X] => p.eval t) (congrFun hN j)
    change (∑ I, (E₀ j I).eval t * (N I).eval t) = 0
    simpa only [E₀,Matrix.mulVec,dotProduct,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Pi.zero_apply,Polynomial.eval_zero] using h
  let g := (E₀.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j))).det
  have hg (t : ℂ) : g.eval t =
      ((originalNormalMatrix (x' t) (y' t) (z' t)).submatrix
        (fun i => er (.inl i)) (fun j => ec (.inl j))).det := by
    unfold g
    have h := (Polynomial.evalRingHom t).map_det
      (E₀.submatrix (fun i => er (.inl i)) (fun j => ec (.inl j)))
    rw [← hE]
    exact h
  have hg0 : g.eval 0 ≠ 0 := by
    rw [hg]
    simpa [x',y',z',pencilValue] using hPivot
  obtain ⟨g',hg'0,hg'⟩ := actual_raw_normal_rank_lower_guard N
  have hgn : g*g' ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ℂ[X] => p.eval 0) h
    exact mul_ne_zero hg0 hg'0 (by simpa only [Polynomial.eval_mul,Polynomial.eval_zero] using hh)
  let S := {t : ℂ | (g*g').eval t ≠ 0}
  have hS : S.Infinite := by
    exact @Set.Finite.infinite_compl ℂ (Infinite.of_injective
      (fun n : ℕ => (n : ℂ)) Nat.cast_injective) _ (Polynomial.finite_setOfPred_isRoot hgn)
  have hRw (t : ℂ) (ht : t ∈ S) :
      (actual_static_support_restriction (N' t) (x' t i) (y' t i) (fun j => (bU i j).val)).rank ≤ w₀ := by
    have ht' : g.eval t * g'.eval t ≠ 0 := by
      change (g*g').eval t ≠ 0 at ht
      rwa [Polynomial.eval_mul] at ht
    have hR : (originalNormalMatrix (x' t) (y' t) (z' t)).rank = Fintype.card k := by
      have hd : ((originalNormalMatrix (x' t) (y' t) (z' t)).submatrix
        (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0 := hg t ▸ left_ne_zero_of_mul ht'
      have hm := Matrix.rank_of_det_ne_zero hd
      have hm' := Matrix.rank_submatrix_le (originalNormalMatrix (x' t) (y' t) (z' t))
        (fun i => er (.inl i)) (fun j => ec (.inl j))
      exact le_antisymm (hMax _ _ _) (hm ▸ hm')
    have hp : finrank ℂ (LinearMap.range (rawNormal (N' t))) =
        finrank ℂ (LinearMap.range (rawNormal N₀)) := by
      apply le_antisymm (hMaxNormal _ _ _ _ hR (hN' t))
      have hv := hg' t (right_ne_zero_of_mul ht')
      change finrank ℂ (LinearMap.range (rawNormal (fun j => (N j).eval 0))) ≤ _ at hv
      rw [funext hN0] at hv
      exact hv
    exact hMaxW _ _ _ _ (hx' t) (hy' t) hR (hN' t) hp i
  obtain ⟨ni,qi,iqi,eR,eC,hL⟩ := hLocal i
  let A := original_support_restrict_rows N (x i) (y i) (ρ i).val (fun j => (bU i j).val)
  let B := A.submatrix (fun j => eR (.inl j)) (fun j => eC (.inl j))
  let C := A.submatrix (fun j => eR (.inl j)) (fun j => eC (.inr j))
  let D := A.submatrix (fun j => eR (.inr j)) (fun j => eC (.inl j))
  let E := A.submatrix (fun j => eR (.inr j)) (fun j => eC (.inr j))
  refine ⟨ni,qi,iqi,eR,eC,B,C,D,E,S,?_,hS,?_,?_⟩
  · ext (i' | i') (j' | j') <;> rfl
  · intro t ht
    exact Eq.trans_le (congrArg Matrix.rank (actual_support_restriction_eval N
      (x i) (y i) (ρ i).val (fun j => (bU i j).val) t)) (hRw t ht)
  · change ((A.map (Polynomial.evalRingHom 0)).submatrix
      (fun j => eR (.inl j)) (fun j => eC (.inl j))).det ≠ 0
    unfold A
    rw [actual_support_restriction_eval]
    simpa [pencilValue,funext hN0] using hL

#print axioms actual_support_curves_regular_of_joint_raw_maxima
end RectangularH3.SharedSpine.Literal
