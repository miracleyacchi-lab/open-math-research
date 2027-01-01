import DuetU2.GenericReceiver
import DuetU2.ReceiverQuot

/-!
# 核のベクトルもパラメータに依存する版、とクラメルの核ベクトル

`receiver_generic` では `ker F_i` に入れる係数の空間 `Wsp u` を固定していた。論文の構成（第8.45〜8.47節）では
`ker F_i = Ψ_i^{-1}(U_i ∩ U_{i+1})` は点の第二ベクトルに依存する。そこで

* 係数ベクトルの有限族 `wP u r : ι → MvPolynomial σ ℂ` と `cfP u r` を与え、
  `Σ_j wP_j yP_j = Σ_t cfP_t yP_t` が多項式として恒等的に成り立つとする（`receiver_generic2`）。
  各点 `x` では `Wsp_x u = span {wP u r (x)}`。
* そのような多項式の核ベクトルは、`n × (n+1)` 行列の余因子（クラメルの公式）で作れる（`cramer_kernel`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

set_option linter.unusedSectionVars false

/-- **クラメルの核ベクトル。** `n × (n+1)` 行列 `C` について `kv k = (-1)^k det(C から第 k 列を除く)` は
`C kv = 0` を満たす。 -/
theorem cramer_kernel {R : Type*} [CommRing R] {n : ℕ} (C : Matrix (Fin n) (Fin (n + 1)) R) :
    C.mulVec (fun k => (-1) ^ (k : ℕ) * det (C.submatrix id k.succAbove)) = 0 := by
  funext r
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => Fin.cases (C r j) (fun i' => C i' j) i
  have h0 : det A = 0 := by
    apply det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm
    funext j; simp [A]
  rw [det_succ_row_zero] at h0
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← h0]
  refine sum_congr rfl (fun k _ => ?_)
  have : A.submatrix Fin.succ k.succAbove = C.submatrix id k.succAbove := by
    ext i j; simp [A]
  rw [this]
  simp [A]; ring

variable {σ : Type*}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 多項式係数の `jvec`。 -/
noncomputable def jvecQ (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (wq : ι → MvPolynomial σ ℂ) : Fin b → MvPolynomial σ ℂ := fun i =>
  ∑ j, MvPolynomial.C (if j ≠ u ∧ lc j = lc u then (vsc j - vsc u) / (uo j - uo u) else 0) * wq j * yP j i

theorem evV_jvecQ (x : σ → ℂ) (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (wq : ι → MvPolynomial σ ℂ) :
    evV x (jvecQ lc uo vsc yP u wq) =
      jvec lc uo vsc (fun t => evV x (yP t)) u (fun j => MvPolynomial.eval x (wq j)) := by
  funext i
  simp only [evV, jvecQ, jvec, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply]
  refine sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, evV, zero_mul]
  ring

/-- 点 `x` での係数の空間。 -/
noncomputable def WspAt {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) (x : σ → ℂ)
    (u : ι) : Submodule ℂ (ι → ℂ) :=
  span ℂ (Set.range fun r => fun j => MvPolynomial.eval x (wP u r j))

/-- 受け手 `g` の多項式の列（係数も多項式）。 -/
noncomputable def recvColQ (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) :
    ((ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (nw u))) → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = g then tensP (yP tm.1) (euP tm.2) else 0)
    (Sum.elim (fun tj => if blk tj.1 = g ∨ nxt (blk tj.1) = g then tensP (euP tj.2) (zP tj.1) else 0)
    (Sum.elim (fun k => if g3 k = g then tensP (yP (t3i k)) (zP (t3i k)) else 0)
      (fun ur => if dst ur.1 = g then tensP (jvecQ lc uo vsc yP ur.1 (wP ur.1 ur.2)) (zP ur.1) else 0)))

theorem recvColQ_span (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k (j, m))) =
    span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) (WspAt wP x)
      t3i g3 g) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨t, m⟩ | ⟨t, j⟩ | k | ⟨u, r⟩
    · by_cases h : blk t = g
      · apply subset_span; left; left; left
        exact ⟨t, h, eu m, by funext j' m'; simp [recvColQ, h, eval_tensP, evV_euP]⟩
      · have : (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g (Sum.inl (t, m)) (j, m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : blk t = g ∨ nxt (blk t) = g
      · apply subset_span; left; left; right
        exact ⟨t, h, eu j, by funext j' m'; simp [recvColQ, h, eval_tensP, evV_euP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inl (t, j))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : g3 k = g
      · apply subset_span; left; right
        exact ⟨k, h, by funext j' m'; simp [recvColQ, h, eval_tensP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inr (Sum.inl k))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : dst u = g
      · apply subset_span; right
        refine ⟨u, h, fun j => MvPolynomial.eval x (wP u r j), subset_span ⟨r, rfl⟩, ?_⟩
        funext j' m'; simp only [recvColQ, Sum.elim_inr, h, if_true, eval_tensP, evV_jvecQ]
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
  · rw [span_le]
    set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k (j, m)))
    rintro _ (((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩)
    · refine tens_mem_of_right S _ (fun m => subset_span ⟨Sum.inl (t, m), ?_⟩) γ
      funext j' m'; simp [recvColQ, ht, eval_tensP, evV_euP]
    · refine tens_mem_of_left S _ (fun j => subset_span ⟨Sum.inr (Sum.inl (t, j)), ?_⟩) β
      funext j' m'; simp [recvColQ, ht, eval_tensP, evV_euP]
    · exact subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), by funext j' m'; simp [recvColQ, hk, eval_tensP]⟩
    · have hle : WspAt wP x u ≤ S.comap ((tensL1 (evV x (zP u))).comp
          (jvecL lc uo vsc (fun t => evV x (yP t)) u)) := by
        rw [WspAt, span_le]
        rintro _ ⟨r, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        refine subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩)), ?_⟩
        funext j' m'
        simp only [recvColQ, Sum.elim_inr, hu, if_true, eval_tensP, evV_jvecQ]; rfl
      exact hle hw

set_option maxHeartbeats 2000000 in
/-- **係数もパラメータに依存する版。** -/
theorem receiver_generic2 {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ)
    (cfP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ)
    (hWb : ∀ u r j, wP u r j ≠ 0 → blk j = blk u)
    (hcf : ∀ u r t, cfP u r t ≠ 0 → blk t = nxt (blk u))
    (hWk : ∀ u r i, ∑ j, wP u r j * yP j i = ∑ t, cfP u r t * yP t i)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hFpt : ∀ u, ∃ x : σ → ℂ, span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤)
    (hcpt : ∀ g, ∃ x : σ → ℂ, span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t))
      (fun t => evV x (zP t)) (WspAt wP x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let FP : (ι ⊕ Fin a) → ((ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (nw u))) →
      Fin b × Fin c → MvPolynomial σ ℂ :=
    Sum.elim (fun u => Sum.elim (fun tm => if blk tm.1 = blk u ∨ blk tm.1 = nxt (blk u) then
        tensP (yP tm.1) (euP tm.2) else 0) (fun _ => 0))
      (fun g => recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g)
  -- `F_i` の条件は `fColP` と同じ形
  have hu : ∀ u x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inl u) k r)) = ⊤ ↔
      span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
        span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := by
    intro u x
    let Wd : ι → Submodule ℂ (ι → ℂ) := fun _ => ⊥
    have hk := (span_curry_top (fun k r =>
      MvPolynomial.eval x (fColP (b := b) (c := c) (κ3 := κ3) blk nxt yP Wd u k r))).trans
      (fColP_span hc blk nxt yP Wd u x)
    rw [← hk]
    -- 列の添字を取り替える（どちらも `ι × Fin c` の部分だけが効く）
    constructor
    · intro h
      rw [eq_top_iff, ← h, span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with tm | k
      · exact subset_span ⟨Sum.inl tm, rfl⟩
      · simp only [SetLike.mem_coe]
        have : (fun r => MvPolynomial.eval x (FP (Sum.inl u) (Sum.inr k) r)) = 0 := by
          funext r; simp [FP]
        rw [this]; exact zero_mem _
    · intro h
      rw [eq_top_iff, ← h, span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with tm | k
      · exact subset_span ⟨Sum.inl tm, rfl⟩
      · simp only [SetLike.mem_coe]
        have : (fun r => MvPolynomial.eval x (fColP (b := b) (c := c) (κ3 := κ3) blk nxt yP Wd u
            (Sum.inr k) r)) = 0 := by
          funext r; simp [fColP]
        rw [this]; exact zero_mem _
  have hg : ∀ g x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inr g) k r)) = ⊤ ↔
      span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t))
        (WspAt wP x) t3i g3 g) = ⊤ :=
    fun g x => by
      have h1 := span_curry_top (fun k r => MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k r))
      rw [recvColQ_span blk nxt lc uo vsc dst yP zP wP t3i g3 g x] at h1
      exact h1
  obtain ⟨x, hx⟩ := exists_common_span_top univ FP (fun i _ => by
    rcases i with u | g
    · obtain ⟨x, hx⟩ := hFpt u
      exact ⟨x, (hu u x).mpr hx⟩
    · obtain ⟨x, hx⟩ := hcpt g
      exact ⟨x, (hg g x).mpr hx⟩)
  refine receiver_yz hN blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) hdist hdst
    (fun u => (hu u x).mp (hx (Sum.inl u) (mem_univ _)))
    (WspAt wP x) (fun u w hw => ?_) (fun u w hw => ?_) t3i g3
    (fun g => (hg g x).mp (hx (Sum.inr g) (mem_univ _)))
  · -- 台の条件
    intro j hwj
    by_contra hb
    let Z : Submodule ℂ (ι → ℂ) := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)
    have hle : WspAt wP x u ≤ Z := by
      rw [WspAt, span_le]; rintro _ ⟨r, rfl⟩
      simp only [SetLike.mem_coe, Z, LinearMap.mem_ker, LinearMap.proj_apply]
      by_cases h0 : wP u r j = 0
      · simp [h0]
      · exact absurd (hWb u r j h0) hb
    exact hwj (hle hw)
  · -- 核の条件
    have hle : WspAt wP x u ≤ (span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)})).comap
        (Fintype.linearCombination ℂ (fun j => evV x (yP j))) := by
      rw [WspAt, span_le]; rintro _ ⟨r, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Fintype.linearCombination_apply]
      have : ∑ j, MvPolynomial.eval x (wP u r j) • evV x (yP j) =
          ∑ t, MvPolynomial.eval x (cfP u r t) • evV x (yP t) := by
        funext i
        have := congrArg (MvPolynomial.eval x) (hWk u r i)
        simpa [evV, Finset.sum_apply, map_sum] using this
      rw [this]
      refine sum_mem (fun t _ => ?_)
      by_cases h : cfP u r t = 0
      · simp [h]
      · exact smul_mem _ _ (subset_span ⟨t, hcf u r t h, rfl⟩)
    have := hle hw
    simpa [Fintype.linearCombination_apply] using this

end RectangularH3.DuetU2
