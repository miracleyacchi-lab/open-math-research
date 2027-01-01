import DuetU2.IntBasis

/-!
# 交わりの基底のパラメータ表示を一点で評価する

点 `x` で係数行列 `C_i(x)` が正則なとき：
* 番号 `i` の点の第二ベクトルの張る空間は基底 `(X_i, X_{prv i}, F_i)(x)` の張る空間（`span_block_eq`）。
* `F_i` の全射性は、`i` と `nxt i` の基底が全体を張ることから従う（`hF_of_basis`）。
* 基底が一次独立なら、番号 `i` に台をもつ係数 `w` で `Σ_t w_t y_t ∈ span X_i(x)` となるものは、全て
  `ker F_i` の係数の空間 `WspAt` に入る（`mem_WspAt`）。すなわち `J` の列に使える係数は
  「結合が `U_i ∩ U_{nxt i}` に入る係数」そのものである。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule

set_option linter.unusedSectionVars false

variable {a b : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/-- 評価した係数行列。 -/
noncomputable def CmE (x : IBVar prv d f b → ℂ) (i : Fin a) : Matrix (Lab prv d f i) (Lab prv d f i) ℂ :=
  (Cm (b := b) i).map (MvPolynomial.eval x)

/-- 評価した基底。 -/
noncomputable def basisE (x : IBVar prv d f b → ℂ) (i : Fin a) (k : Lab prv d f i) : Fin b → ℂ :=
  evV x (basisv i k)

theorem evV_ibY (x : IBVar prv d f b → ℂ) (t : IBPt prv d f) :
    evV x (ibY t) = ∑ k, CmE x t.1 t.2 k • basisE x t.1 k := by
  funext m
  simp [evV, ibY, CmE, basisE, Finset.sum_apply, map_sum]

/-- 番号 `i` の点の第二ベクトルの張る空間。 -/
theorem span_block_eq (x : IBVar prv d f b → ℂ) (i : Fin a) (hdet : (CmE x i).det ≠ 0) :
    span ℂ ((fun t => evV x (ibY t)) '' {t : IBPt prv d f | t.1 = i}) =
      span ℂ (Set.range (basisE x i)) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨t, ht, rfl⟩
    show evV x (ibY t) ∈ _
    rw [evV_ibY]
    exact sum_mem (fun k _ => smul_mem _ _ (subset_span (by
      obtain ⟨j, l⟩ := t
      change j = i at ht
      subst ht
      exact ⟨k, rfl⟩)))
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    -- `basis_k = det⁻¹ Σ_t adj(C)_{k t} y_t`
    set A := CmE x i
    have hsum : ∑ t, A.adjugate k t • evV x (ibY (b := b) ⟨i, t⟩) = A.det • basisE x i k := by
      funext m
      simp only [evV_ibY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact adj_sum A (fun k' => basisE x i k' m) k
    have : basisE x i k = A.det⁻¹ • ∑ t, A.adjugate k t • evV x (ibY (b := b) ⟨i, t⟩) := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    rw [this]
    exact smul_mem _ _ (sum_mem (fun t _ => smul_mem _ _ (subset_span ⟨⟨i, t⟩, rfl, rfl⟩)))

/-- **`F_i` の全射性を基底から。** -/
theorem hF_of_basis (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (i : Fin a)
    (hdi : (CmE x i).det ≠ 0) (hdn : (CmE x (nxt i)).det ≠ 0)
    (hspan : span ℂ (Set.range (basisE x i)) ⊔ span ℂ (Set.range (basisE x (nxt i))) = ⊤) :
    span ℂ ((fun t => evV x (ibY (b := b) t)) '' {j : IBPt prv d f | j.1 = i}) ⊔
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {t : IBPt prv d f | t.1 = nxt i}) = ⊤ := by
  rw [span_block_eq x i hdi, span_block_eq x (nxt i) hdn]; exact hspan

/-- 評価した `ker F_i` の係数。 -/
theorem eval_wv (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1))
    (k : Lab prv d f u.1) :
    MvPolynomial.eval x (wv (b := b) nxt u r ⟨u.1, k⟩) =
      (CmE x (nxt u.1)).det * (CmE x u.1).adjugate (Sum.inl r) k := by
  rw [wv_self, map_mul, RingHom.map_det]
  have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval x) (Cm (b := b) u.1)) (Sum.inl r)) k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [this]; rfl

/-- **`J` の列に使える係数。** -/
theorem mem_WspAt (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f)
    (hdi : (CmE x u.1).det ≠ 0) (hdn : (CmE x (nxt u.1)).det ≠ 0)
    (hli : LinearIndependent ℂ (basisE x u.1))
    (w : IBPt prv d f → ℂ) (hw0 : ∀ t : IBPt prv d f, t.1 ≠ u.1 → w t = 0)
    (hX : ∑ t, w t • evV x (ibY (b := b) t) ∈ span ℂ (Set.range fun r => basisE x u.1 (Sum.inl r))) :
    w ∈ WspAt (nw := fun u => d u.1) (wv (b := b) nxt) x u := by
  classical
  obtain ⟨i, l⟩ := u
  simp only at hdi hdn hli hw0 hX ⊢
  let wk : Lab prv d f i → ℂ := fun k => w ⟨i, k⟩
  have hsum : ∑ t, w t • evV x (ibY (b := b) t) = ∑ k, wk k • evV x (ibY (b := b) ⟨i, k⟩) := by
    rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => by simp [hw0 ⟨j, _⟩ hj]) (by simp)]
  rw [hsum] at hX
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  have h1 : ∑ k, wk k • evV x (ibY (b := b) ⟨i, k⟩) =
      ∑ k', (∑ k, wk k * CmE x i k k') • basisE x i k' := by
    simp_rw [evV_ibY, smul_sum, smul_smul, sum_smul]
    rw [Finset.sum_comm]
  have h2 : ∑ r, c r • basisE x i (Sum.inl r) = ∑ k', (Sum.elim c 0 k' : ℂ) • basisE x i k' := by
    rw [Fintype.sum_sum_type]; simp
  have hcoef : ∀ k', ∑ k, wk k * CmE x i k k' = (Sum.elim c 0 k' : ℂ) := by
    intro k'
    have hg : ∑ k', (∑ k, wk k * CmE x i k k' - Sum.elim c 0 k') • basisE x i k' = 0 := by
      simp_rw [sub_smul]
      rw [sum_sub_distrib, ← h1, ← h2, hc, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hg k')
  have hwk : ∀ k, (CmE x i).det * wk k = ∑ r, c r * (CmE x i).adjugate (Sum.inl r) k := by
    intro k
    have h3 : ∀ k'', ∑ k', CmE x i k'' k' * (CmE x i).adjugate k' k =
        if k'' = k then (CmE x i).det else 0 := by
      intro k''
      have := congrFun (congrFun (mul_adjugate (CmE x i)) k'') k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have e1 : ∑ k', (∑ k'', wk k'' * CmE x i k'' k') * (CmE x i).adjugate k' k =
        (CmE x i).det * wk k := by
      simp_rw [sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, h3]
      simp [mul_comm]
    rw [← e1]
    simp_rw [hcoef]
    rw [Fintype.sum_sum_type]; simp
  have hdecomp : w = ∑ r, (c r / ((CmE x i).det * (CmE x (nxt i)).det)) •
      (fun t => MvPolynomial.eval x (wv (b := b) nxt ⟨i, l⟩ r t)) := by
    funext t
    obtain ⟨j, k⟩ := t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj
      simp_rw [show ∀ r, MvPolynomial.eval x (wv (b := b) nxt ⟨j, l⟩ r ⟨j, k⟩) =
          (CmE x (nxt j)).det * (CmE x j).adjugate (Sum.inl r) k from fun r => eval_wv x nxt ⟨j, l⟩ r k]
      have e2 : ∑ r, c r / ((CmE x j).det * (CmE x (nxt j)).det) *
          ((CmE x (nxt j)).det * (CmE x j).adjugate (Sum.inl r) k) =
          (∑ r, c r * (CmE x j).adjugate (Sum.inl r) k) / (CmE x j).det := by
        rw [div_eq_mul_inv, Finset.sum_mul]; refine sum_congr rfl (fun r _ => ?_); field_simp
      rw [e2, ← hwk k]
      field_simp
      rfl
    · rw [hw0 ⟨j, k⟩ hj]
      symm
      refine sum_eq_zero (fun r _ => ?_)
      simp [wv, hj]
  rw [hdecomp]
  exact sum_mem (fun r _ => smul_mem _ _ (subset_span ⟨r, rfl⟩))

end RectangularH3.DuetU2
