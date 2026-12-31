import DuetU2.ABound

/-!
# 第8.58節 二組の階数の下界（第二空間の直和分割）

二組の列族 (69) を同じ `C^x ⊗ C^l` に置く。第二空間を `C^x = C^v ⊕ C^w` に分け、第一組を前の `v` 座標、
第二組を後の `w` 座標に置けば、二組の張る空間は交わらず、階数は和になる（`jsplit_realized`）：

  `A(v, l; P, n) + A(w, l; Q, n') ≤ rank`。

これは論文の `J(x,l)` の第三の場合の式 `A(v,l;P,n) + A(x−v,l;Q,n')` に当たる。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/-- 行列の行を線形写像で写す。 -/
def rowMap {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) :
    (Fin k' → Fin l → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun T r m := M (fun r' => T r' m) r
  map_add' T T' := by funext r m; simp only [Pi.add_apply]; rw [show (fun r' => T r' m + T' r' m) =
    (fun r' => T r' m) + (fun r' => T' r' m) from rfl, map_add]; rfl
  map_smul' c T := by funext r m; simp only [Pi.smul_apply, RingHom.id_apply]; rw [show (fun r' => c • T r' m) =
    c • (fun r' => T r' m) from rfl, map_smul]; rfl

theorem rowMap_tensor {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (y : Fin k' → ℂ) (z : Fin l → ℂ) :
    rowMap M (tensor y z) = tensor (M y) z := by
  funext r m
  simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, tensor]
  rw [show (fun r' => y r' * z m) = z m • y by funext r'; simp [mul_comm], map_smul]
  simp [mul_comm]

theorem rowMap_injective {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (hM : Function.Injective M) :
    Function.Injective (rowMap (l := l) M) := by
  intro T T' h
  funext r' m
  have : M (fun r' => T r' m) = M (fun r' => T' r' m) := by
    funext r; exact congrFun (congrFun h r) m
  exact congrFun (hM this) r'

/-- 列族 (69) の第二ベクトルを線形写像で写すと、族は `rowMap` の像になる。 -/
theorem family69_rowMap {p P k k' l : ℕ} (hp : p ≤ P) (s v c : Fin P → ℂ) (Y : Fin P → Fin k' → ℂ)
    (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)) (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) :
    rowMap M '' family69 hp s v c Y z W ⊆ family69 hp s v c (fun h => M (Y h)) z W := by
  rintro _ ⟨T, hT, rfl⟩
  rcases hT with ⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩
  · exact Or.inl ⟨h, by rw [rowMap_tensor]⟩
  · refine Or.inr ⟨h, w, hw, ?_⟩
    rw [rowMap_tensor, map_sum]
    simp only [map_smul]

theorem finrank_family69_rowMap {p P k k' l : ℕ} (hp : p ≤ P) (s v c : Fin P → ℂ)
    (Y : Fin P → Fin k' → ℂ) (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (hM : Function.Injective M) :
    finrank ℂ (span ℂ (family69 hp s v c Y z W)) =
      finrank ℂ (span ℂ (rowMap M '' family69 hp s v c Y z W)) := by
  rw [Submodule.span_image]
  exact (Submodule.equivMapOfInjective _ (rowMap_injective M hM) _).finrank_eq

/-- 前の座標への埋め込み。 -/
def embL (v w : ℕ) : (Fin v → ℂ) →ₗ[ℂ] (Fin (v + w) → ℂ) where
  toFun y := Fin.append y 0
  map_add' y y' := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c y := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]

/-- 後の座標への埋め込み。 -/
def embR (v w : ℕ) : (Fin w → ℂ) →ₗ[ℂ] (Fin (v + w) → ℂ) where
  toFun y := Fin.append 0 y
  map_add' y y' := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c y := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]

theorem embL_injective (v w : ℕ) : Function.Injective (embL v w) := by
  intro y y' h; funext i
  have := congrFun h (Fin.castAdd w i)
  simpa [embL, Fin.append_left] using this

theorem embR_injective (v w : ℕ) : Function.Injective (embR v w) := by
  intro y y' h; funext i
  have := congrFun h (Fin.natAdd v i)
  simpa [embR, Fin.append_right] using this

theorem range_rowMap_disjoint (v w l : ℕ) :
    Disjoint (LinearMap.range (rowMap (l := l) (embL v w))) (LinearMap.range (rowMap (l := l) (embR v w))) := by
  rw [Submodule.disjoint_def]
  rintro T ⟨A, rfl⟩ ⟨B, hB⟩
  funext r m
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · have := congrFun (congrFun hB (Fin.castAdd w i)) m
    simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, embL, embR, Fin.append_left,
      Pi.zero_apply] at this
    simp [rowMap, embL, Fin.append_left, ← this]
  · simp [rowMap, embL, Fin.append_right]

/-- **二組の下界（第二空間の直和分割）。** -/
theorem jsplit_realized {P Q v w l d d' : ℕ} (hdP : d + 1 ≤ P) (hdQ : d' + 1 ≤ Q) :
    ∃ (s1 v1 c1 : Fin P → ℂ) (Y1 : Fin P → Fin (v + w) → ℂ) (z1 : Fin P → Fin l → ℂ)
      (W1 : Submodule ℂ (Fin P → ℂ))
      (s2 v2 c2 : Fin Q → ℂ) (Y2 : Fin Q → Fin (v + w) → ℂ) (z2 : Fin Q → Fin l → ℂ)
      (W2 : Submodule ℂ (Fin Q → ℂ)),
      Function.Injective s1 ∧ finrank ℂ W1 = d ∧ Function.Injective s2 ∧ finrank ℂ W2 = d' ∧
      Abound v l P (d + 1) + Abound w l Q (d' + 1) ≤
        finrank ℂ (span ℂ (family69 (le_refl P) s1 v1 c1 Y1 z1 W1 ∪
          family69 (le_refl Q) s2 v2 c2 Y2 z2 W2)) := by
  obtain ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, hr1⟩ := abound_realized (x := v) (l := l) hdP
  obtain ⟨s2, v2, c2, Y2, z2, W2, hs2, hW2, hr2⟩ := abound_realized (x := w) (l := l) hdQ
  refine ⟨s1, v1, c1, fun h => embL v w (Y1 h), z1, W1, s2, v2, c2, fun h => embR v w (Y2 h), z2, W2,
    hs1, hW1, hs2, hW2, ?_⟩
  set F1 := family69 (le_refl P) s1 v1 c1 Y1 z1 W1
  set F2 := family69 (le_refl Q) s2 v2 c2 Y2 z2 W2
  have e1 := finrank_family69_rowMap (le_refl P) s1 v1 c1 Y1 z1 W1 (embL v w) (embL_injective v w)
  have e2 := finrank_family69_rowMap (le_refl Q) s2 v2 c2 Y2 z2 W2 (embR v w) (embR_injective v w)
  have hsub1 := family69_rowMap (le_refl P) s1 v1 c1 Y1 z1 W1 (embL v w)
  have hsub2 := family69_rowMap (le_refl Q) s2 v2 c2 Y2 z2 W2 (embR v w)
  set G1 := span ℂ (rowMap (l := l) (embL v w) '' F1)
  set G2 := span ℂ (rowMap (l := l) (embR v w) '' F2)
  have hdisj : Disjoint G1 G2 := by
    refine (range_rowMap_disjoint v w l).mono ?_ ?_
    · rw [span_le]; rintro _ ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
    · rw [span_le]; rintro _ ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
  have hle : G1 ⊔ G2 ≤ span ℂ (family69 (le_refl P) s1 v1 c1 (fun h => embL v w (Y1 h)) z1 W1 ∪
      family69 (le_refl Q) s2 v2 c2 (fun h => embR v w (Y2 h)) z2 W2) := by
    rw [span_union]
    exact sup_le_sup (span_mono hsub1) (span_mono hsub2)
  calc Abound v l P (d + 1) + Abound w l Q (d' + 1)
      ≤ finrank ℂ G1 + finrank ℂ G2 := Nat.add_le_add (e1 ▸ hr1) (e2 ▸ hr2)
    _ = finrank ℂ ↥(G1 ⊔ G2) := by
        have := Submodule.finrank_sup_add_finrank_inf_eq G1 G2
        rw [hdisj.eq_bot, finrank_bot] at this; omega
    _ ≤ _ := Submodule.finrank_mono hle

end RectangularH3.DuetU2
