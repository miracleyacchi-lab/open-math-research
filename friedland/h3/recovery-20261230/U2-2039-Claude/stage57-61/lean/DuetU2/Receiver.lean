import DuetU2.GroupLimit

/-!
# 第8.44節 受け手ごとの計算を同じ配置に戻す原則

第8章の配置（第8.36節）では、各点の組が一つの行き先 `dst` をもち、速度は `vv_t = vsc_t e_{dst t}`。
関係の列としては (54) の列 `J_u(w)`（`w ∈ ker F_i`、評価位置 `u`）だけを使い、(55) の列は数えない。
このとき `η → 0` の極限で各列は一つの成分 `dst u` にだけ台をもち、その成分の商での像は

  `(P_g Σ_j w_j (vsc_j - vsc_u)/(uo_j - uo_u) y_j) ⊗ (Q_g z_u)`（`j` は `u` と同じ組）

すなわち第8.37節の列族 (69) の元になる。通常列 `e_g ⊗ y_α ⊗ z_α` の像は `P_g y_α ⊗ Q_g z_α`。
従って「各受け手 `g` で、そこへ送る列と通常列の像が `C^{K_g} ⊗ C^{ℓ_g}` を張る」ことから `S_r` が従う
（`receiver_assembly`）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 成分の中の積 `β ⊗ γ`。 -/
def tens {k l : ℕ} (β : Fin k → ℂ) (γ : Fin l → ℂ) : Fin k → Fin l → ℂ := fun i j => β i * γ j

theorem PiQ_t3 {K ℓ : Fin a → ℕ} (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ) (g' : Fin a) (β : Fin b → ℂ) (γ : Fin c → ℂ) (g : Fin a) :
    PiQ P Q (t3 g' β γ) g = if g = g' then tens ((P g).mulVec β) ((Q g).mulVec γ) else 0 := by
  funext k l
  simp only [PiQ, LinearMap.coe_mk, AddHom.coe_mk, t3, ev]
  by_cases h : g = g'
  · simp only [h, if_true, one_mul, tens, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  · simp [h]

/-- 直和の各成分を、その成分だけに台をもつ列で張れば全体を張る。 -/
theorem span_top_of_components {κ : Type*} {M : Fin a → Type*} [∀ g, AddCommGroup (M g)]
    [∀ g, Module ℂ (M g)] (F : κ → (g : Fin a) → M g) (cmp : κ → Fin a)
    (hsupp : ∀ k g, g ≠ cmp k → F k g = 0)
    (hcomp : ∀ g, span ℂ ((fun k => F k g) '' {k | cmp k = g}) = ⊤) :
    span ℂ (Set.range F) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine sum_mem (fun g _ => ?_)
  have hx : x g ∈ span ℂ ((fun k => F k g) '' {k | cmp k = g}) := (hcomp g) ▸ mem_top
  have hle : span ℂ ((fun k => F k g) '' {k | cmp k = g}) ≤
      (span ℂ (Set.range F)).comap (LinearMap.single ℂ M g) := by
    rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    show Pi.single g (F k g) ∈ span ℂ (Set.range F)
    have : Pi.single g (F k g) = F k := by
      funext g'
      by_cases h : g' = g
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, hsupp k g' (by rw [show cmp k = g from hk]; exact h)]
    rw [this]; exact subset_span ⟨k, rfl⟩
  exact hle hx

/-- 列 `J_u(w)` の第二因子。 -/
noncomputable def jvec (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) (w : ι → ℂ) : Fin b → ℂ :=
  ∑ j, (if j ≠ u ∧ lc j = lc u then w j * ((vsc j - vsc u) / (uo j - uo u)) else 0) • y j

/-- `w` について線形。 -/
noncomputable def jvecL (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) : (ι → ℂ) →ₗ[ℂ] (Fin b → ℂ) where
  toFun w := jvec lc uo vsc y u w
  map_add' w w' := by
    simp only [jvec, Pi.add_apply, ← sum_add_distrib, ← add_smul]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp [add_mul])
  map_smul' r w := by
    simp only [jvec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_smul]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp [mul_assoc])

/-- `J_u(w)` の関係の係数。 -/
def wmJ (u : ι) (w : ι → ℂ) : ι → ι → ℂ := fun u' j => if u' = u then w j else 0

theorem lim0_wmJ (blk : ι → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (u : ι) (w : ι → ℂ) (hw : ∀ j, w j ≠ 0 → blk j = blk u) :
    lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ u w) = t3 (dst u) (jvec lc uo vsc y u w) (z u) := by
  funext ijk
  simp only [lim0, wmJ, t3, jvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, sum_eq_single u (fun u' _ hu' => by simp [hu']) (by simp)]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [if_true]
  by_cases h1 : j = u
  · simp [h1]
  · by_cases h2 : lc j = lc u
    · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, if_true, or_false, if_false, not_true_eq_false]
      by_cases hw0 : w j = 0
      · simp [hw0]
      · rw [hdst j u (hw j hw0) h2]; ring
    · simp [h1, h2]

theorem relOK_wmJ (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (u : ι) (w : ι → ℂ) (hw : ∀ j, w j ≠ 0 → blk j = blk u)
    (cf : ι → ℂ) (hcf : ∀ t, cf t ≠ 0 → blk t = nxt (blk u))
    (hY : ∑ j, w j • y j = ∑ t, cf t • y t) :
    RelOK blk nxt y z 0 (fun t m => -(cf t * z u m)) 0 (wmJ u w) := by
  intro ijk
  obtain ⟨i, k, l⟩ := ijk
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, sub_zero, zero_sub]
  have h1 : ∑ uj : ι × ι, pair0 blk nxt y z (wmJ u w) uj.1 uj.2 (i, k, l) =
      ev (nxt (blk u)) i * ((∑ j, w j • y j) k * z u l) := by
    rw [Fintype.sum_prod_type, sum_eq_single u (fun u' _ hu' => by simp [pair0, wmJ, hu']) (by simp)]
    simp only [pair0, wmJ, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hw0 : w j = 0
    · simp [hw0]
    · rw [hw j hw0]; ring
  have h2 : ∑ j, ev (blk j) i * (y j k * -(cf j * z u l)) =
      -(ev (nxt (blk u)) i * ((∑ t, cf t • y t) k * z u l)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl (fun t _ => ?_)
    by_cases hc : cf t = 0
    · simp [hc]
    · rw [hcf t hc]; ring
  rw [h1, h2, hY]; ring

/-- **第8.44節の原則。** 各受け手で、送られる列 `J_u(w)` と通常列の商での像が全体を張れば `S_r`。 -/
theorem receiver_assembly {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (hF : ∀ u, span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∑ j, w j • y j ∈ span ℂ (y '' {t | blk t = nxt (blk u)}))
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hcomp : ∀ g, span ℂ ({x | ∃ k, g3 k = g ∧ x = tens ((P g).mulVec (y (t3i k))) ((Q g).mulVec (z (t3i k)))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u,
        x = tens ((P g).mulVec (jvec lc uo vsc y u w)) ((Q g).mulVec (z u))}) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let Bs := fun u => Module.finBasis ℂ (Wsp u)
  let κ5 := Σ u : ι, Fin (finrank ℂ (Wsp u))
  let wf : κ5 → ι → ℂ := fun k => (Bs k.1 k.2 : ι → ℂ)
  have hwf : ∀ k, wf k ∈ Wsp k.1 := fun k => (Bs k.1 k.2).2
  -- 関係の係数（右辺の展開）
  have hex : ∀ k : κ5, ∃ cf : ι → ℂ, (∀ t, cf t ≠ 0 → blk t = nxt (blk k.1)) ∧
      ∑ j, wf k j • y j = ∑ t, cf t • y t := by
    intro k
    have hm := hWk k.1 (wf k) (hwf k)
    rw [Fintype.mem_span_image_iff_exists_fun] at hm
    obtain ⟨c0, hc0⟩ := hm
    refine ⟨fun t => if h : blk t = nxt (blk k.1) then c0 ⟨t, h⟩ else 0, ?_, ?_⟩
    · intro t ht; by_contra h; exact ht (dif_neg h)
    · rw [← hc0]
      symm
      rw [← sum_filter_add_sum_filter_not univ (fun t => blk t = nxt (blk k.1))]
      rw [show ∑ t ∈ univ.filter (fun t => ¬ blk t = nxt (blk k.1)),
          (if h : blk t = nxt (blk k.1) then c0 ⟨t, h⟩ else 0) • y t = 0 from
        sum_eq_zero (fun t ht => by simp only [mem_filter] at ht; simp [ht.2]), add_zero]
      rw [Finset.sum_subtype (univ.filter fun t => blk t = nxt (blk k.1)) (p := fun t => blk t = nxt (blk k.1))
        (by simp)]
      exact sum_congr rfl (fun (t : {t // blk t = nxt (blk k.1)}) _ => by simp only [dif_pos t.2]; rfl)
  choose cf hcf1 hcf2 using hex
  refine group_limit (K := K) (ℓ := ℓ) hN blk nxt lc uo (fun t => vsc t • ev (dst t)) y z P Q hQ hYg hZg
    (fun u => ?_) t3i (fun k => ev (g3 k)) (fun k => wmJ k.1 (wf k)) (fun k u j hju hw => ?_)
    (fun _ => 0) (fun k t m => -(cf k t * z k.1 m)) (fun _ => 0)
    (fun k => relOK_wmJ blk nxt y z k.1 (wf k) (hWb k.1 _ (hwf k)) (cf k) (hcf1 k) (hcf2 k)) ?_
  · rw [eq_top_iff, ← hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    intro j hj
    by_cases h : j = u
    · exact Or.inl h
    · exact Or.inr ⟨hj, hdist j u h hj⟩
  · simp only [wmJ] at hw
    split_ifs at hw with h
    · subst h
      have hb := hWb _ _ (hwf k) j hw
      exact ⟨hb, hdist j _ hju hb⟩
    · exact absurd rfl hw
  · -- 像が全体を張る
    apply span_top_of_quot (PiQ P Q) _ _ le_rfl
    let F : κ3 ⊕ κ5 → (g : Fin a) → Fin (K g) → Fin (ℓ g) → ℂ := Sum.elim
      (fun k => PiQ P Q (t3 (g3 k) (y (t3i k)) (z (t3i k))))
      (fun k => PiQ P Q (t3 (dst k.1) (jvec lc uo vsc y k.1 (wf k)) (z k.1)))
    have hT3 : ∀ k : κ3, (fun ijk : Fin a × Fin b × Fin c => ev (g3 k) ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) =
        t3 (g3 k) (y (t3i k)) (z (t3i k)) := fun k => rfl
    have hJ : ∀ k : κ5, lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k)) =
        t3 (dst k.1) (jvec lc uo vsc y k.1 (wf k)) (z k.1) :=
      fun k => lim0_wmJ blk lc uo vsc dst y z hdst k.1 (wf k) (hWb k.1 _ (hwf k))
    have himg : PiQ P Q '' (Set.range (fun k ijk => ev (g3 k) ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
        Set.range (fun k => lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k)))) = Set.range F := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.Sum.elim_range]
      congr 1
      funext k
      rcases k with k | k
      · rfl
      · show PiQ P Q (lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k))) = _
        rw [hJ]; rfl
    rw [himg]
    refine span_top_of_components F (Sum.elim g3 (fun k => dst k.1)) ?_ ?_
    · intro k g hg
      rcases k with k | k
      · simp only [F, Sum.elim_inl, PiQ_t3]; exact if_neg hg
      · simp only [F, Sum.elim_inr, PiQ_t3]; exact if_neg hg
    · intro g
      rw [eq_top_iff, ← hcomp g, span_le]
      rintro x (⟨k, hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
      · apply subset_span
        refine ⟨Sum.inl k, hk, ?_⟩
        simp only [F, Sum.elim_inl, PiQ_t3, hk, if_true]
      · -- `w` を基底で展開
        let L : (ι → ℂ) →ₗ[ℂ] (Fin (K g) → Fin (ℓ g) → ℂ) :=
          { toFun := fun w' => tens ((P g).mulVec (jvecL lc uo vsc y u w')) ((Q g).mulVec (z u))
            map_add' := fun w1 w2 => by
              funext i j; simp only [map_add, Matrix.mulVec_add, tens, Pi.add_apply]; ring
            map_smul' := fun r w1 => by
              funext i j; simp only [map_smul, Matrix.mulVec_smul, tens, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]; ring }
        have hWsp : Wsp u = span ℂ (Set.range fun r => (Bs u r : ι → ℂ)) := by
          have : Set.range (fun r => (Bs u r : ι → ℂ)) = (Wsp u).subtype '' Set.range (Bs u) := by
            rw [← Set.range_comp]; rfl
          rw [this, ← Submodule.map_span, (Bs u).span_eq, Submodule.map_top, Submodule.range_subtype]
        have hmem : L w ∈ span ℂ (L '' Set.range fun r => (Bs u r : ι → ℂ)) := by
          rw [← Submodule.map_span, ← hWsp]; exact ⟨w, hw, rfl⟩
        refine span_mono ?_ hmem
        rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        refine ⟨Sum.inr ⟨u, r⟩, hu, ?_⟩
        simp only [F, Sum.elim_inr, PiQ_t3, hu, if_true]
        rfl

end RectangularH3.DuetU2
