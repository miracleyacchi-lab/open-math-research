import DuetU2.Lemma85
import DuetU2.Generic
import DuetU2.GenericReceiver

/-!
# (69) の列族を行列で表し、射影（座標の切り詰め）と両立させる

第8.58〜8.59節の下界 `J(x, l)`、`H(x)` では、補充方向や追加点の第三直線で割った後の階数を使う。
補充方向を第二空間の末尾の座標、追加点の直線を第三空間の末尾の座標に取れば、割ることは
`Y`、`z` の座標の切り詰めになる。ここでは

* 対角の自由な値 `cc` は張る空間を変えないこと（`span_family69_cc`）、
* `W` の基底 `Wb` の行だけを使った列 `famCols` が (69) と同じ空間を張ること（`span_famCols`）、
* 列を並べた行列 `famMat` の階数がその次元であり（`rank_famMat`）、
  `Y`、`z` を切り詰めた列族の行列は行の部分行列であること（`famMat_trunc`）

を示す。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

variable {p P K l d : ℕ}

/-- 基底の行と対角零で作った (69) の列。 -/
noncomputable def famCols (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) : (Fin P ⊕ Fin P × Fin d) → Fin K → Fin l → ℂ :=
  Sum.elim (fun h => tensor (Y h) (z h))
    (fun hr => tensor (∑ j : Fin p, (Wb hr.2 j * ratio s vv 0 hr.1 (Fin.castLE hp j)) • Y (Fin.castLE hp j))
      (z hr.1))

/-- `J` の列は係数について線形で、対角の値は通常列の倍を足すだけ。 -/
theorem famJ_cc (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (w : Fin p → ℂ) (h : Fin P) :
    tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) =
      tensor (∑ j : Fin p, (w j * ratio s vv 0 h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) +
        (∑ j : Fin p, if Fin.castLE hp j = h then w j * cc h else 0) • tensor (Y h) (z h) := by
  have hsplit : ∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j) =
      ∑ j : Fin p, (w j * ratio s vv 0 h (Fin.castLE hp j)) • Y (Fin.castLE hp j) +
        (∑ j : Fin p, if Fin.castLE hp j = h then w j * cc h else 0) • Y h := by
    rw [sum_smul, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : Fin.castLE hp j = h
    · simp only [ratio, if_pos hj, Pi.zero_apply, mul_zero, zero_smul, zero_add]; rw [hj]
    · simp [ratio, hj]
  rw [hsplit]
  funext a b
  simp [tensor, add_mul, mul_assoc]

theorem famJ_lin (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (h : Fin P) : ∃ L : (Fin p → ℂ) →ₗ[ℂ] (Fin K → Fin l → ℂ), ∀ w,
      L w = tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) := by
  refine ⟨{ toFun := fun w => tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) •
      Y (Fin.castLE hp j)) (z h), map_add' := ?_, map_smul' := ?_ }, fun w => rfl⟩
  · intro w w'; funext a b
    simp only [tensor, Pi.add_apply, add_mul, add_smul, sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  · intro c w; funext a b
    simp only [tensor, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl (fun j _ => by ring)

/-- **対角の値と係数の基底は張る空間を変えない。** -/
theorem span_famCols (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) :
    span ℂ (Set.range (famCols hp s vv Y z Wb)) = span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨col, rfl⟩
    rcases col with h | ⟨h, r⟩
    · exact subset_span (Or.inl ⟨h, rfl⟩)
    · show famCols hp s vv Y z Wb (Sum.inr (h, r)) ∈ _
      simp only [famCols, Sum.elim_inr]
      have e := famJ_cc hp s vv cc Y z (Wb r) h
      have hmem : tensor (∑ j : Fin p, (Wb r j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h)
          ∈ span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) :=
        subset_span (Or.inr ⟨h, Wb r, subset_span ⟨r, rfl⟩, rfl⟩)
      have ho : tensor (Y h) (z h) ∈ span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) :=
        subset_span (Or.inl ⟨h, rfl⟩)
      rw [e] at hmem
      have := sub_mem hmem (smul_mem _ (∑ j : Fin p, if Fin.castLE hp j = h then Wb r j * cc h else 0) ho)
      simpa using this
  · rw [span_le]
    rintro _ (⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩)
    · exact subset_span ⟨Sum.inl h, rfl⟩
    · rw [famJ_cc hp s vv cc Y z w h]
      refine add_mem ?_ (smul_mem _ _ (subset_span ⟨Sum.inl h, rfl⟩))
      obtain ⟨L, hL⟩ := famJ_lin hp s vv 0 Y z h
      rw [← hL]
      have hle : span ℂ (Set.range Wb) ≤ (span ℂ (Set.range (famCols hp s vv Y z Wb))).comap L := by
        rw [span_le]; rintro _ ⟨r, rfl⟩
        rw [SetLike.mem_coe, mem_comap, hL]
        exact subset_span ⟨Sum.inr (h, r), rfl⟩
      exact hle hw

/-- 列を並べた行列（行は第二・第三座標の組）。 -/
noncomputable def famMat (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) : Matrix (Fin K × Fin l) (Fin P ⊕ Fin P × Fin d) ℂ :=
  Matrix.of fun ab col => famCols hp s vv Y z Wb col ab.1 ab.2

/-- 行列の階数は列の張る空間の次元。 -/
theorem rank_of_cols {K' l' : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin K' → Fin l' → ℂ) :
    (Matrix.of fun (ab : Fin K' × Fin l') i => v i ab.1 ab.2).rank = finrank ℂ (span ℂ (Set.range v)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hr : Set.range v = (curryE K' l').toLinearMap ''
      Set.range (Matrix.of fun (ab : Fin K' × Fin l') i => v i ab.1 ab.2).col := by
    rw [← Set.range_comp]; rfl
  rw [hr, ← Submodule.map_span, LinearEquiv.finrank_map_eq]

theorem rank_famMat (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) :
    (famMat hp s vv Y z Wb).rank = finrank ℂ (span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb)))) := by
  rw [← span_famCols hp s vv cc Y z Wb]
  exact rank_of_cols _

/-- **切り詰め。** `Y`、`z` の座標を初めの `x`、`m` 個に切り詰めた列族の行列は行の部分行列。 -/
theorem famMat_trunc (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) {x m : ℕ} (hx : x ≤ K) (hm : m ≤ l) :
    famMat hp s vv (fun h a => Y h (Fin.castLE hx a)) (fun h b => z h (Fin.castLE hm b)) Wb =
      (famMat hp s vv Y z Wb).submatrix (fun ab => (Fin.castLE hx ab.1, Fin.castLE hm ab.2)) id := by
  ext ab col
  rcases col with h | ⟨h, r⟩
  · rfl
  · simp [famMat, famCols, tensor, Finset.sum_apply]

end RectangularH3.DuetU2
