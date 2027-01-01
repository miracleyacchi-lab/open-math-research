import DuetU2.Lemma733

/-!
# 第7.77節 補題7.33（商の形）

`lemma733_limit` の仮定（五種の列の極限が全空間を張る）を、論文の形
「第三因子・第二因子を動かす列と差商の第一部分を除いた商 `⊕_g V_g` を、通常列と関係の列が張る」
に直す。成分 `g` の商は `P_g ⊗ Q_g`（行列 `P_g : K_g × b`、`Q_g : ℓ_g × c`、どちらも全射）で表す。

除く部分空間が商写像の核を含むための条件（論文の第7.77節の階数条件）:
* `P_g` の核は番号 `g` の点の第二ベクトルで張られる（`im Y_g`）。
* `Q_g` の核は番号 `g` と、`nxt` で `g` に移る番号の点の第三ベクトルで張られる（`[Z_g Z_{g-1}]`）。
* `nxt (blk u) = g` の各点 `u` で、同じ番号の点（`u` 自身と傾きの異なる点）の第二ベクトルと
  `im Y_g` の和が全体（`F_i` の全射性）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- `e_g ⊗ β ⊗ γ`。 -/
def t3 (g : Fin a) (β : Fin b → ℂ) (γ : Fin c → ℂ) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => ev g ijk.1 * (β ijk.2.1 * γ ijk.2.2)

/-- 第三因子について線形。 -/
def t3L (g : Fin a) (β : Fin b → ℂ) : (Fin c → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun γ := t3 g β γ
  map_add' _ _ := by funext ijk; simp only [t3, Pi.add_apply]; ring
  map_smul' _ _ := by funext ijk; simp only [t3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- 第二因子について線形。 -/
def t3R (g : Fin a) (γ : Fin c → ℂ) : (Fin b → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun β := t3 g β γ
  map_add' _ _ := by funext ijk; simp only [t3, Pi.add_apply]; ring
  map_smul' _ _ := by funext ijk; simp only [t3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {K ℓ : Fin a → ℕ}

/-- 商写像 `⊕_g P_g ⊗ Q_g`。 -/
def PiQ (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ) :
    (Fin a × Fin b × Fin c → ℂ) →ₗ[ℂ] ((g : Fin a) → Fin (K g) → Fin (ℓ g) → ℂ) where
  toFun v g k l := ∑ j, ∑ m, P g k j * Q g l m * v (g, j, m)
  map_add' _ _ := by
    funext g k l; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext g k l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- 単位ベクトル（一般の長さ）。 -/
def eu {n : ℕ} (j : Fin n) : Fin n → ℂ := fun j' => if j' = j then 1 else 0

theorem vec_eq_sum_eu {n : ℕ} (v : Fin n → ℂ) : v = ∑ j, v j • eu j := by
  funext j'; simp [eu, Finset.sum_apply]

/-- 核の分解：`P_g ⊗ Q_g` の核の元は、`P_g` の核と全体の積、全体と `Q_g` の核の積の和。 -/
theorem ker_PiQ_le (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec) (S : Submodule ℂ (Fin a × Fin b × Fin c → ℂ))
    (hP0 : ∀ g y γ, (P g).mulVec y = 0 → t3 g y γ ∈ S)
    (hQ0 : ∀ g β z, (Q g).mulVec z = 0 → t3 g β z ∈ S) :
    LinearMap.ker (PiQ P Q) ≤ S := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  -- 右逆
  choose Rv hRv using fun g (l : Fin (ℓ g)) => hQ g (eu l)
  have hQR : ∀ g (l' l : Fin (ℓ g)), ∑ m, Q g l' m * Rv g l m = if l' = l then 1 else 0 := by
    intro g l' l
    have := congrFun (hRv g l) l'
    simpa [Matrix.mulVec, dotProduct, eu] using this
  -- 成分ごとの行列と分解
  let VQ : ∀ g, Fin b → Fin (ℓ g) → ℂ := fun g j l => ∑ m, v (g, j, m) * Q g l m
  let row : ∀ g, Fin b → Fin c → ℂ := fun g j m => v (g, j, m) - ∑ l, VQ g j l * Rv g l m
  have hrow : ∀ g j, (Q g).mulVec (row g j) = 0 := by
    intro g j; funext l'
    simp only [Matrix.mulVec, dotProduct, row, mul_sub, sum_sub_distrib, mul_sum, Pi.zero_apply]
    rw [sum_comm (s := univ) (t := univ)]
    have : ∑ l, ∑ m, Q g l' m * (VQ g j l * Rv g l m) = VQ g j l' := by
      simp_rw [show ∀ l m, Q g l' m * (VQ g j l * Rv g l m) = VQ g j l * (Q g l' m * Rv g l m)
        from fun _ _ => by ring, ← mul_sum, hQR]
      simp
    rw [this]; simp only [VQ]; rw [sub_eq_zero]
    exact sum_congr rfl (fun _ _ => by ring)
  have hcol : ∀ g l, (P g).mulVec (fun j => VQ g j l) = 0 := by
    intro g l; funext k
    have := congrFun (congrFun (congrFun hv g) k) l
    simp only [PiQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, VQ, mul_sum, Pi.zero_apply]
    rw [← this]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have hdec : v = ∑ g, ((∑ j, t3 g (eu j) (row g j)) + ∑ l, t3 g (fun j => VQ g j l) (Rv g l)) := by
    funext ijk
    obtain ⟨i, j, m⟩ := ijk
    simp only [Finset.sum_apply, Pi.add_apply, t3, ev, eu, row]
    rw [sum_eq_single i (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
    simp only [if_true, one_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    ring
  rw [hdec]
  refine sum_mem (fun g _ => add_mem (sum_mem (fun j _ => hQ0 g _ _ (hrow g j)))
    (sum_mem (fun l _ => hP0 g _ _ (hcol g l))))

/-- 抽象的な原理：核を含む部分空間と、像が全体を張る列から、全体が張られる。 -/
theorem span_top_of_quot {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (S0 : Submodule ℂ E) (T : Set E) (hker : LinearMap.ker L ≤ S0)
    (hT : span ℂ (L '' T) = ⊤) : S0 ⊔ span ℂ T = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h1 : L v ∈ span ℂ (L '' T) := hT ▸ mem_top
  rw [← Submodule.map_span] at h1
  obtain ⟨t, ht, htv⟩ := h1
  have : v - t ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, map_sub, htv, sub_self]
  have hv : v = (v - t) + t := by abel
  rw [hv]
  exact add_mem (mem_sup_left (hker this)) (mem_sup_right ht)

/-- 有効な差商の対の指示関数。 -/
noncomputable def wmInd (blk : ι → Fin a) (s : ι → ℂ) (uj : ι × ι) : ι → ι → ℂ := by
  classical
  exact fun u j => if u = uj.1 ∧ j = uj.2 ∧ (j = u ∨ (blk j = blk u ∧ s j ≠ s u)) then 1 else 0

theorem wmInd_ok (blk : ι → Fin a) (s : ι → ℂ) (uj : ι × ι) : WmOK blk s (wmInd blk s uj) := by
  intro u j hju hw
  simp only [wmInd] at hw
  split_ifs at hw with h
  · exact h.2.2.resolve_left hju
  · exact absurd rfl hw

theorem sum_pair0_wmInd (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (u j : ι) (hv : j = u ∨ (blk j = blk u ∧ s j ≠ s u)) :
    (fun ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wmInd blk s (u, j)) uj.1 uj.2 ijk) =
      t3 (nxt (blk j)) (y j) (z u) := by
  funext ijk
  rw [sum_eq_single (u, j)]
  · simp [pair0, wmInd, hv, t3]
  · intro uj _ huj
    simp only [pair0, wmInd]
    rw [if_neg]; · ring
    rintro ⟨h1, h2, -⟩; exact huj (Prod.ext h1 h2)
  · simp

/-- **補題7.33（商の形、核との和で述べる版）。** -/
theorem lemma733_quotK (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ)
    (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  refine lemma733_limit (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) hN
    (fun tm : ι × Fin c => tm.1) (fun tm => eu tm.2) (fun tm : ι × Fin b => tm.1) (fun tm => eu tm.2)
    t3i u3 (fun uj : ι × ι => wmInd blk s uj) (fun uj => wmInd_ok blk s uj)
    wm5 h5 lam5 γ5 β5 hrel ?_
  set Fam := (Sum.elim (fun (k : ι × Fin c) (ijk : Fin a × Fin b × Fin c) =>
      ev (blk k.1) ijk.1 * (y k.1 ijk.2.1 * eu k.2 ijk.2.2))
    (Sum.elim (fun (k : ι × Fin b) (ijk : Fin a × Fin b × Fin c) =>
      ev (blk k.1) ijk.1 * (eu k.2 ijk.2.1 * z k.1 ijk.2.2))
    (Sum.elim (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2))
    (Sum.elim (fun (k : ι × ι) ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wmInd blk s k) uj.1 uj.2 ijk)
      (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))) :
    (ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (ι × ι) ⊕ κ5 → Fin a × Fin b × Fin c → ℂ) with hFam
  set S := span ℂ (Set.range Fam)
  -- 生成元が S に入る
  have hS1 : ∀ t m, t3 (blk t) (y t) (eu m) ∈ S := fun t m =>
    subset_span ⟨Sum.inl (t, m), rfl⟩
  have hS2 : ∀ t j, t3 (blk t) (eu j) (z t) ∈ S := fun t j =>
    subset_span ⟨Sum.inr (Sum.inl (t, j)), rfl⟩
  have hS4 : ∀ u j, (j = u ∨ (blk j = blk u ∧ s j ≠ s u)) → t3 (nxt (blk j)) (y j) (z u) ∈ S := by
    intro u j hv
    rw [← sum_pair0_wmInd blk nxt s y z u j hv]
    exact subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, j)))), rfl⟩
  -- 双線形の閉包
  have hS1' : ∀ t γ, t3 (blk t) (y t) γ ∈ S := by
    intro t γ
    have : t3 (blk t) (y t) γ = t3L (blk t) (y t) γ := rfl
    rw [this, vec_eq_sum_eu γ, map_sum]
    exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (hS1 t m))
  have hS2' : ∀ t β, t3 (blk t) β (z t) ∈ S := by
    intro t β
    have : t3 (blk t) β (z t) = t3R (blk t) (z t) β := rfl
    rw [this, vec_eq_sum_eu β, map_sum]
    exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (hS2 t m))
  have hY : ∀ g y' γ, y' ∈ span ℂ (y '' {t | blk t = g}) → t3 g y' γ ∈ S := by
    intro g y' γ hy
    have : span ℂ (y '' {t | blk t = g}) ≤ S.comap (t3R g γ) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      show t3 g (y t) γ ∈ S
      rw [← show blk t = g from ht]; exact hS1' t γ
    exact this hy
  have hZu : ∀ u β, t3 (nxt (blk u)) β (z u) ∈ S := by
    intro u β
    have hβ : β ∈ span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
        span ℂ (y '' {t | blk t = nxt (blk u)}) := (hF u) ▸ mem_top
    have : span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
        span ℂ (y '' {t | blk t = nxt (blk u)}) ≤ S.comap (t3R (nxt (blk u)) (z u)) := by
      apply sup_le
      · rw [span_le]; rintro _ ⟨j, hj, rfl⟩
        show t3 (nxt (blk u)) (y j) (z u) ∈ S
        have hb : blk j = blk u := by
          rcases hj with rfl | ⟨h, -⟩
          · rfl
          · exact h
        rw [← hb]; exact hS4 u j hj
      · rw [span_le]; rintro _ ⟨t, ht, rfl⟩
        show t3 (nxt (blk u)) (y t) (z u) ∈ S
        rw [← show blk t = nxt (blk u) from ht]; exact hS1' t (z u)
    exact this hβ
  have hZ : ∀ g β z', z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}) →
      t3 g β z' ∈ S := by
    intro g β z' hz
    have : span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}) ≤
        S.comap (t3L g β) := by
      apply sup_le
      · rw [span_le]; rintro _ ⟨t, ht, rfl⟩
        show t3 g β (z t) ∈ S
        rw [← show blk t = g from ht]; exact hS2' t β
      · rw [span_le]; rintro _ ⟨u, hu, rfl⟩
        show t3 g β (z u) ∈ S
        rw [← show nxt (blk u) = g from hu]; exact hZu u β
    exact this hz
  have hker : LinearMap.ker (PiQ P Q) ≤ S :=
    ker_PiQ_le P Q hQ S (fun g y' γ h => hY g y' γ (hYg g y' h))
      (fun g β z' h => hZ g β z' (hZg g z' h))
  have hT : (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)) ⊆ Set.range Fam := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))), rfl⟩
  rw [eq_top_iff, ← hspan]
  exact sup_le hker (span_mono hT)

/-- **補題7.33（商の形）。** 通常列と関係の列の `⊕_g P_g ⊗ Q_g` による像が全体を張れば `S_r`。 -/
theorem lemma733_quot (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ)
    (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : span ℂ (PiQ P Q '' (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) :=
  lemma733_quotK (N := N) hN blk nxt s Vx y z P Q hQ hYg hZg hF t3i u3 wm5 h5 lam5 γ5 β5 hrel
    (span_top_of_quot (PiQ P Q) _ _ le_rfl hspan)

end RectangularH3.DuetU2
