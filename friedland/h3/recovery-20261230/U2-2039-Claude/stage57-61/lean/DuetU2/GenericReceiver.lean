import DuetU2.ReceiverYZ
import DuetU2.Generic

/-!
# 受け手ごとの条件を一般の点で同時に課す

論文の第8.44節：「成分ごとに証明した小行列式の非消滅を同時選択で課す」。点の第二・第三ベクトルを
多変数多項式 `yP, zP`（変数 `σ`）で与える。`ker F_i` に入れたい係数 `w ∈ Wsp u` については、
`Σ_j w_j yP_j = Σ_t cf_t yP_t`（`t` は次の番号）が多項式として恒等的に成り立つとする（パラメータ表示で
核の形を課す）。このとき

* 各 `u` について `F_i` の全射性（`hF`）がどこか一点で成り立ち、
* 各受け手 `g` について受け手の条件（`receiver_yz` の `hcomp`）がどこか一点で成り立てば、

全ての条件が共通の一点で同時に成り立ち、`S_r`（`ComplexSpanD`）が従う（`receiver_generic`）。
各受け手で別々の特殊化（標準基底の選択など）を使ってよい、という論文の手続きの形式化である。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

set_option linter.unusedSectionVars false

variable {σ : Type*}

/-- 有限個の「列が全体を張る」条件は、それぞれ一点で成り立てば共通の一点で同時に成り立つ。 -/
theorem exists_common_span_top {R κ ιc : Type*} [Fintype R] [Fintype κ] (s : Finset ιc)
    (F : ιc → κ → R → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, ∃ x : σ → ℂ, span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r)) = ⊤) :
    ∃ x : σ → ℂ, ∀ i ∈ s, span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r)) = ⊤ := by
  classical
  let M : ∀ _ : ιc, Matrix R κ (MvPolynomial σ ℂ) := fun i => Matrix.of fun r k => F i k r
  have hcol : ∀ i (x : σ → ℂ), ((M i).map (MvPolynomial.eval x)).rank =
      finrank ℂ (span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r))) := by
    intro i x; rw [Matrix.rank_eq_finrank_span_cols]; congr 2
  have hfull : ∀ (S : Submodule ℂ (R → ℂ)), S = ⊤ ↔ Fintype.card R ≤ finrank ℂ S := by
    intro S; constructor
    · rintro rfl; rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro hS; apply Submodule.eq_top_of_finrank_eq; apply le_antisymm (Submodule.finrank_le _)
      rwa [Module.finrank_fintype_fun_eq_card]
  have hg : ∀ i ∈ s, GenericRankGE (M i) (Fintype.card R) := by
    intro i hi; obtain ⟨x, hx⟩ := h i hi
    exact genericRankGE_of_point (M i) x (by rw [hcol]; exact (hfull _).mp hx)
  obtain ⟨x, hx⟩ := exists_point_of_genericRankGE s M (fun _ => Fintype.card R) hg
  exact ⟨x, fun i hi => (hfull _).mpr (by rw [← hcol]; exact hx i hi)⟩

/-- 行列と一列の並びの同型。 -/
def curryE (b c : ℕ) : (Fin b × Fin c → ℂ) ≃ₗ[ℂ] (Fin b → Fin c → ℂ) where
  toFun v j m := v (j, m)
  invFun M r := M r.1 r.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- 一列の並びと行列の形で、全体を張る条件は同じ。 -/
theorem span_curry_top {κ : Type*} {b c : ℕ} (G : κ → Fin b × Fin c → ℂ) :
    span ℂ (Set.range G) = ⊤ ↔ span ℂ (Set.range fun k (j : Fin b) (m : Fin c) => G k (j, m)) = ⊤ := by
  have hr : (Set.range fun k (j : Fin b) (m : Fin c) => G k (j, m)) = (curryE b c).toLinearMap '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [hr, ← Submodule.map_span]
  exact (Submodule.map_eq_top_iff (e := curryE b c)).symm

/-- `tens` の第一因子についての線形写像。 -/
def tensL1 {k l : ℕ} (γ : Fin l → ℂ) : (Fin k → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun β := tens β γ
  map_add' _ _ := by funext i j; simp [tens, add_mul]
  map_smul' _ _ := by funext i j; simp [tens, mul_assoc]

/-- `tens` の第二因子についての線形写像。 -/
def tensL2 {k l : ℕ} (β : Fin k → ℂ) : (Fin l → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun γ := tens β γ
  map_add' _ _ := by funext i j; simp [tens, mul_add]
  map_smul' _ _ := by funext i j; simp [tens]; ring

theorem tens_mem_of_right {k l : ℕ} (S : Submodule ℂ (Fin k → Fin l → ℂ)) (β : Fin k → ℂ)
    (h : ∀ m, tens β (eu m) ∈ S) (γ : Fin l → ℂ) : tens β γ ∈ S := by
  have : tens β γ = tensL2 β γ := rfl
  rw [this, vec_eq_sum_eu γ, map_sum]
  exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (h m))

theorem tens_mem_of_left {k l : ℕ} (S : Submodule ℂ (Fin k → Fin l → ℂ)) (γ : Fin l → ℂ)
    (h : ∀ j, tens (eu j) γ ∈ S) (β : Fin k → ℂ) : tens β γ ∈ S := by
  have : tens β γ = tensL1 γ β := rfl
  rw [this, vec_eq_sum_eu β, map_sum]
  exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (h m))

theorem span_tens_top {k l : ℕ} : span ℂ {x : Fin k → Fin l → ℂ | ∃ β γ, x = tens β γ} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have : M = ∑ j, ∑ m, M j m • tens (eu j) (eu m) := by
    funext j' m'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens, eu]
    rw [sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    rw [sum_eq_single m' (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
    simp
  rw [this]
  exact sum_mem (fun j _ => sum_mem (fun m _ => smul_mem _ _ (subset_span ⟨_, _, rfl⟩)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 評価。 -/
noncomputable def evV {n : ℕ} (x : σ → ℂ) (v : Fin n → MvPolynomial σ ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval x (v i)

/-- 受け手 `g` の条件の集合（`receiver_yz` の `hcomp` と同じ）。 -/
def recvSet (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) : Set (Fin b → Fin c → ℂ) :=
  {x | ∃ t, blk t = g ∧ ∃ γ, x = tens (y t) γ} ∪
    {x | ∃ t, (blk t = g ∨ nxt (blk t) = g) ∧ ∃ β, x = tens β (z t)} ∪
    {x | ∃ k, g3 k = g ∧ x = tens (y (t3i k)) (z (t3i k))} ∪
    {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}

/-- 多項式の `jvec`。 -/
noncomputable def jvecP (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι) (w : ι → ℂ) :
    Fin b → MvPolynomial σ ℂ := fun i =>
  ∑ j, MvPolynomial.C (if j ≠ u ∧ lc j = lc u then w j * ((vsc j - vsc u) / (uo j - uo u)) else 0) * yP j i

theorem evV_jvecP (x : σ → ℂ) (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (w : ι → ℂ) : evV x (jvecP lc uo vsc yP u w) = jvec lc uo vsc (fun t => evV x (yP t)) u w := by
  funext i
  simp only [evV, jvecP, jvec, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply]
  refine sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_eq_mul, evV]

/-- 多項式の積。 -/
noncomputable def tensP {k l : ℕ} (β : Fin k → MvPolynomial σ ℂ) (γ : Fin l → MvPolynomial σ ℂ)
    (r : Fin k × Fin l) : MvPolynomial σ ℂ := β r.1 * γ r.2

theorem eval_tensP {k l : ℕ} (x : σ → ℂ) (β : Fin k → MvPolynomial σ ℂ) (γ : Fin l → MvPolynomial σ ℂ)
    (r : Fin k × Fin l) : MvPolynomial.eval x (tensP β γ r) = tens (evV x β) (evV x γ) r.1 r.2 := by
  simp [tensP, tens, evV]

/-- 多項式の単位ベクトル。 -/
noncomputable def euP {n : ℕ} (m : Fin n) : Fin n → MvPolynomial σ ℂ := fun i => MvPolynomial.C (eu m i)

theorem evV_euP {n : ℕ} (x : σ → ℂ) (m : Fin n) : evV x (euP (σ := σ) m) = eu m := by
  funext i; simp [evV, euP]

/-- 列の添字。 -/
abbrev RCol (ι κ3 : Type*) (Wsp : ι → Submodule ℂ (ι → ℂ)) :=
  (ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (finrank ℂ (Wsp u)))

/-- 受け手 `g` の多項式の列。 -/
noncomputable def recvColP (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) :
    RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = g then tensP (yP tm.1) (euP tm.2) else 0)
    (Sum.elim (fun tj => if blk tj.1 = g ∨ nxt (blk tj.1) = g then tensP (euP tj.2) (zP tj.1) else 0)
    (Sum.elim (fun k => if g3 k = g then tensP (yP (t3i k)) (zP (t3i k)) else 0)
      (fun ur => if dst ur.1 = g then
        tensP (jvecP lc uo vsc yP ur.1 (Module.finBasis ℂ (Wsp ur.1) ur.2 : ι → ℂ)) (zP ur.1) else 0)))

/-- `F_i` の全射の条件の多項式の列。 -/
noncomputable def fColP (blk : ι → Fin a) (nxt : Fin a → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (u : ι) :
    RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = blk u ∨ blk tm.1 = nxt (blk u) then tensP (yP tm.1) (euP tm.2) else 0)
    (fun _ => 0)

theorem recvColP_span (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k (j, m))) =
    span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) Wsp t3i g3 g) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨t, m⟩ | ⟨t, j⟩ | k | ⟨u, r⟩
    · by_cases h : blk t = g
      · apply subset_span; left; left; left
        exact ⟨t, h, eu m, by funext j' m'; simp [recvColP, h, eval_tensP, evV_euP]⟩
      · have : (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g (Sum.inl (t, m)) (j, m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : blk t = g ∨ nxt (blk t) = g
      · apply subset_span; left; left; right
        exact ⟨t, h, eu j, by funext j' m'; simp [recvColP, h, eval_tensP, evV_euP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inl (t, j))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : g3 k = g
      · apply subset_span; left; right
        exact ⟨k, h, by funext j' m'; simp [recvColP, h, eval_tensP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inr (Sum.inl k))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : dst u = g
      · apply subset_span; right
        refine ⟨u, h, (Module.finBasis ℂ (Wsp u) r : ι → ℂ), (Module.finBasis ℂ (Wsp u) r).2, ?_⟩
        funext j' m'; simp only [recvColP, Sum.elim_inr, h, if_true, eval_tensP, evV_jvecP]
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
  · rw [span_le]
    set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k (j, m)))
    rintro _ (((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩)
    · refine tens_mem_of_right S _ (fun m => subset_span ⟨Sum.inl (t, m), ?_⟩) γ
      funext j' m'; simp [recvColP, ht, eval_tensP, evV_euP]
    · refine tens_mem_of_left S _ (fun j => subset_span ⟨Sum.inr (Sum.inl (t, j)), ?_⟩) β
      funext j' m'; simp [recvColP, ht, eval_tensP, evV_euP]
    · exact subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), by funext j' m'; simp [recvColP, hk, eval_tensP]⟩
    · set Bs := Module.finBasis ℂ (Wsp u)
      have hwe : w = ∑ r, Bs.repr ⟨w, hw⟩ r • (Bs r : ι → ℂ) := by
        have := congrArg Subtype.val (Bs.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      have : tens (jvec lc uo vsc (fun t => evV x (yP t)) u w) (evV x (zP u)) =
          tensL1 (evV x (zP u)) (jvecL lc uo vsc (fun t => evV x (yP t)) u w) := rfl
      rw [this, hwe, map_sum, map_sum]
      refine sum_mem (fun r _ => ?_)
      rw [map_smul, map_smul]
      refine smul_mem _ _ (subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩)), ?_⟩)
      funext j' m'
      simp only [recvColP, Sum.elim_inr, hu, if_true, eval_tensP, evV_jvecP]; rfl

theorem fColP_span (hc : 0 < c) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (u : ι)
    (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k (j, m))) = ⊤ ↔
    span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := by
  classical
  set y := fun t => evV x (yP t)
  set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k (j, m)))
  have hU : span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) =
      span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) := by
    rw [← span_union, ← Set.image_union]; rfl
  rw [hU]
  constructor
  · intro h
    rw [eq_top_iff]
    intro β _
    have hβ : tens β (eu ⟨0, hc⟩) ∈ S := h ▸ mem_top
    let col0 : (Fin b → Fin c → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
      { toFun := fun M j => M j ⟨0, hc⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : S ≤ (span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)})).comap col0 := by
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases k with ⟨t, m⟩ | k
      · by_cases h1 : blk t = blk u ∨ blk t = nxt (blk u)
        · by_cases hm : (⟨0, hc⟩ : Fin c) = m
          · have : col0 (fun (j : Fin b) (m' : Fin c) =>
                MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = y t := by
              funext j; simp [col0, fColP, h1, eval_tensP, evV_euP, tens, eu, hm, y]
            rw [this]; exact subset_span ⟨t, h1, rfl⟩
          · have : col0 (fun (j : Fin b) (m' : Fin c) =>
                MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = 0 := by
              funext j; simp [col0, fColP, h1, eval_tensP, evV_euP, tens, eu, hm]
            rw [this]; exact zero_mem _
        · have : col0 (fun (j : Fin b) (m' : Fin c) =>
              MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = 0 := by
            funext j; simp [col0, fColP, h1]
          rw [this]; exact zero_mem _
      · have : col0 (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inr k) (j, m'))) = 0 := by
          funext j; simp [col0, fColP]
        rw [this]; exact zero_mem _
    have := hle hβ
    simpa [col0, tens, eu] using this
  · intro h
    rw [eq_top_iff, ← span_tens_top, span_le]
    rintro _ ⟨β, γ, rfl⟩
    have hβ : β ∈ span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) := h ▸ mem_top
    refine tens_mem_of_right _ β (fun m => ?_) γ
    have hle : span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) ≤ S.comap (tensL1 (eu m)) := by
      rw [span_le]
      rintro _ ⟨t, ht, rfl⟩
      change blk t = blk u ∨ blk t = nxt (blk u) at ht
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      exact subset_span ⟨Sum.inl (t, m), by
        funext j' m'; simp [fColP, ht, eval_tensP, evV_euP, y, tensL1]⟩
    exact hle hβ

set_option maxHeartbeats 2000000 in
/-- **受け手ごとの条件を一般の点で同時に課す。** -/
theorem receiver_generic {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∃ cf : ι → MvPolynomial σ ℂ, (∀ t, cf t ≠ 0 → blk t = nxt (blk u)) ∧
      ∀ i, ∑ j, MvPolynomial.C (w j) * yP j i = ∑ t, cf t * yP t i)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hFpt : ∀ u, ∃ x : σ → ℂ, span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤)
    (hcpt : ∀ g, ∃ x : σ → ℂ, span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t))
      (fun t => evV x (zP t)) Wsp t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let FP : (ι ⊕ Fin a) → RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
    Sum.elim (fun u => fColP (κ3 := κ3) blk nxt yP Wsp u)
      (fun g => recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g)
  have hu : ∀ u x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inl u) k r)) = ⊤ ↔
      span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
        span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := fun u x =>
    (span_curry_top (fun k r => MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k r))).trans
      (fColP_span hc blk nxt yP Wsp u x)
  have hg : ∀ g x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inr g) k r)) = ⊤ ↔
      span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) Wsp t3i g3 g) = ⊤ :=
    fun g x => by
      have h1 := span_curry_top (fun k r => MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k r))
      rw [recvColP_span blk nxt lc uo vsc dst yP zP Wsp t3i g3 g x] at h1
      exact h1
  obtain ⟨x, hx⟩ := exists_common_span_top univ FP (fun i _ => by
    rcases i with u | g
    · obtain ⟨x, hx⟩ := hFpt u
      exact ⟨x, (hu u x).mpr hx⟩
    · obtain ⟨x, hx⟩ := hcpt g
      exact ⟨x, (hg g x).mpr hx⟩)
  refine receiver_yz hN blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) hdist hdst
    (fun u => (hu u x).mp (hx (Sum.inl u) (mem_univ _)))
    Wsp hWb (fun u w hw => ?_) t3i g3 (fun g => (hg g x).mp (hx (Sum.inr g) (mem_univ _)))
  obtain ⟨cf, hcf1, hcf2⟩ := hWk u w hw
  have : ∑ j, w j • evV x (yP j) = ∑ t, MvPolynomial.eval x (cf t) • evV x (yP t) := by
    funext i
    have := congrArg (MvPolynomial.eval x) (hcf2 i)
    simpa [evV, Finset.sum_apply, map_sum] using this
  rw [this]
  refine sum_mem (fun t _ => ?_)
  by_cases h : cf t = 0
  · simp [h]
  · exact smul_mem _ _ (subset_span ⟨t, hcf1 t h, rfl⟩)

end RectangularH3.DuetU2
