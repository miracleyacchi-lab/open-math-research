import DuetU2.IntBasisPoint

/-!
# 一つの組の商データを実現する行列（第8.47節の基本形）

組の点 `p` 個に、補題8.5 が要求する係数の空間 `W_A`（`d` 次元、行列 `Bw` の行で張る）を
`ker F_i` の組への制限として実現したい。正則な `p × p` 行列 `G = [R | Kb]`（`Bw R = I`、`Kb` は `ker Bw` の基底）を
係数行列の組の部分に置けば、`W_A` の元 `w` は `wᵀ G` が後ろの `p - d` 列で零になる（`group_matrix`）。
すなわち組の点の第二ベクトルの結合 `Σ w_t y_t` は前の `d` 個の基底（交わり `X_i`）に入り、
`W_A ⊆ ker F_i`。さらに `G` は正則なので、組の点の商での像 `P y_t` は任意に指定できる。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

/-- **組の行列。** 階数 `d` の `d × (d + e)` 行列 `Bw` について、正則な `G` で `Bw G` の後ろ `e` 列が零のものがある。 -/
theorem group_matrix {d e : ℕ} (Bw : Matrix (Fin d) (Fin (d + e)) ℂ)
    (hsurj : Function.Surjective Bw.mulVec)
    (hker : finrank ℂ (LinearMap.ker (Matrix.mulVecLin Bw)) = e) :
    ∃ G : Matrix (Fin (d + e)) (Fin (d + e)) ℂ, G.det ≠ 0 ∧
      ∀ (r : Fin d) (k : Fin e), (Bw * G) r (Fin.natAdd d k) = 0 := by
  classical
  -- 右逆の列
  choose Rv hRv using fun r : Fin d => hsurj (eu r)
  -- 核の基底
  set Kr := LinearMap.ker (Matrix.mulVecLin Bw)
  let bK : Basis (Fin e) ℂ Kr := (Module.finBasis ℂ Kr).reindex (finCongr hker)
  let col : Fin (d + e) → Fin (d + e) → ℂ := Fin.append (fun r => Rv r) (fun k => (bK k : Fin (d + e) → ℂ))
  let G : Matrix (Fin (d + e)) (Fin (d + e)) ℂ := Matrix.of fun i j => col j i
  have hcolL : ∀ r, col (Fin.castAdd e r) = Rv r := fun r => by simp [col, Fin.append_left]
  have hcolR : ∀ k, col (Fin.natAdd d k) = (bK k : Fin (d + e) → ℂ) := fun k => by
    simp [col, Fin.append_right]
  have hBK : ∀ k, Bw.mulVec (bK k : Fin (d + e) → ℂ) = 0 := fun k => (bK k).2
  refine ⟨G, ?_, ?_⟩
  · -- 列が一次独立
    intro hdet0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hc0
    -- `Bw` を掛けて前半の係数が零
    have hGc : ∑ j, c j • col j = 0 := by
      funext i
      have := congrFun hc i
      simpa [G, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
    rw [Fin.sum_univ_add] at hGc
    simp only [hcolL, hcolR] at hGc
    have h1 : ∀ r, c (Fin.castAdd e r) = 0 := by
      intro r
      have := congrArg Bw.mulVec hGc
      rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_zero] at this
      simp only [Matrix.mulVec_smul, hRv, hBK, smul_zero, sum_const_zero, add_zero] at this
      have := congrFun this r
      simpa [Finset.sum_apply, eu] using this
    simp only [h1, zero_smul, sum_const_zero, zero_add] at hGc
    have h2 : ∀ k, c (Fin.natAdd d k) = 0 := by
      have hli := bK.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      apply hli
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hGc
    funext j
    refine Fin.addCases (fun r => ?_) (fun k => ?_) j
    · exact h1 r
    · exact h2 k
  · intro r k
    have := congrFun (hBK k) r
    simp only [Matrix.mul_apply, G, Matrix.of_apply, hcolR]
    simpa [Matrix.mulVec, dotProduct] using this

end RectangularH3.DuetU2
