import DuetU2.IntBasisPoint
import DuetU2.GroupMatrix

/-!
# 第三因子も受け手ごとに自由にした、具体的な条件への書き換え

`intbasis_generic` では第三ベクトル `z_t` を交わりの基底の変数の多項式として固定していた。
ここでは変数に `z_t` の成分を加え（`ZVar`）、第三ベクトルも点ごとに自由に動かす。
その上で、各受け手の条件を**多項式を使わない具体的な線形代数**の条件に書き換える（`intbasis_concrete`）：

* 各 `u` について、具体的な交わりの基底 `X`、自由なベクトル `F`、正則な係数行列 `C` で
  番号 `u.1` と `nxt u.1` の基底が全体を張るものがある（`F_i` の全射）。
* 各受け手 `g` について、具体的な `X, F, C, z` で、行き先が `g` の点 `u` の番号の係数行列が正則・基底が独立であり、
  `J` の列の係数を「番号 `u.1` に台をもち結合が `span X_{u.1}` に入る係数」全体として、受け手の集合が全体を張る。

これらから `S_r`（`ComplexSpanD`）。受け手ごとにパラメータの点は別々に選んでよい（第8.44節の同時選択）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule

set_option linter.unusedSectionVars false

variable {a b c : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/-- 変数：交わりの基底のパラメータと第三ベクトルの成分。 -/
abbrev ZVar (prv : Fin a → Fin a) (d f : Fin a → ℕ) (b c : ℕ) :=
  IBVar prv d f b ⊕ (IBPt prv d f × Fin c)

/-- 第二ベクトル。 -/
noncomputable def yZ (t : IBPt prv d f) : Fin b → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun m => MvPolynomial.rename Sum.inl (ibY t m)

/-- 第三ベクトル（自由な変数）。 -/
noncomputable def zZ (t : IBPt prv d f) : Fin c → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun m => MvPolynomial.X (Sum.inr (t, m))

/-- `ker F_i` の係数。 -/
noncomputable def wZ (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun t => MvPolynomial.rename Sum.inl (wv (b := b) nxt u r t)

/-- 右辺の係数。 -/
noncomputable def cZ {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun t => MvPolynomial.rename Sum.inl (cfv (b := b) hpn u r t)

theorem evV_yZ (x : ZVar prv d f b c → ℂ) (t : IBPt prv d f) :
    evV x (yZ (c := c) t) = evV (x ∘ Sum.inl) (ibY (b := b) t) := by
  funext m; simp [evV, yZ, MvPolynomial.eval_rename]

theorem WspAt_wZ (x : ZVar prv d f b c → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f) :
    WspAt (nw := fun u => d u.1) (wZ (b := b) (c := c) nxt) x u =
      WspAt (nw := fun u => d u.1) (wv (b := b) nxt) (x ∘ Sum.inl) u := by
  simp [WspAt, wZ, MvPolynomial.eval_rename]

/-- **第三因子も自由にした同時選択。** -/
theorem intbasisZ_generic {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFpt : ∀ u : IBPt prv d f, ∃ x : ZVar prv d f b c → ℂ,
      span ℂ ((fun t => evV x (yZ (c := c) t)) '' {j : IBPt prv d f | j.1 = u.1}) ⊔
      span ℂ ((fun t => evV x (yZ (c := c) t)) '' {t : IBPt prv d f | t.1 = nxt u.1}) = ⊤)
    (hcpt : ∀ g, ∃ x : ZVar prv d f b c → ℂ, span ℂ (recvSet Sigma.fst nxt lc uo vsc dst
      (fun t => evV x (yZ (c := c) t)) (fun t => evV x (zZ (b := b) t))
      (WspAt (nw := fun u => d u.1) (wZ (b := b) (c := c) nxt) x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine receiver_generic2 hN hc Sigma.fst nxt lc uo vsc dst yZ zZ hdist hdst
    (nw := fun u => d u.1) (wZ nxt) (cZ hpn) (fun u r t h => ?_) (fun u r t h => ?_)
    (fun u r m => ?_) t3i g3 hFpt hcpt
  · apply wv_supp (b := b) nxt u r t
    intro h0; apply h; unfold wZ; rw [h0, map_zero]
  · apply cfv_supp (b := b) hpn u r t
    intro h0; apply h; unfold cZ; rw [h0, map_zero]
  · simp only [wZ, cZ, yZ, ← map_mul, ← map_sum, kernel_identity hpn u r m]

/-! ### 具体的な点 -/

/-- 番号 `i` の具体的な基底。 -/
def bC (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (i : Fin a) : Lab prv d f i → Fin b → ℂ :=
  Sum.elim (Xc i) (Sum.elim (Xc (prv i)) (Fc i))

/-- 具体的な第二ベクトル。 -/
def yC (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (t : IBPt prv d f) : Fin b → ℂ :=
  ∑ k, Cc t.1 t.2 k • bC Xc Fc t.1 k

/-- 具体的な点。 -/
def ptZ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (zc : IBPt prv d f → Fin c → ℂ) :
    ZVar prv d f b c → ℂ :=
  Sum.elim (Sum.elim (fun v => Xc v.1 v.2.1 v.2.2)
    (Sum.elim (fun v => Fc v.1 v.2.1 v.2.2) (fun v => Cc v.1 v.2.1 v.2.2)))
    (fun v => zc v.1 v.2)

section
variable (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (zc : IBPt prv d f → Fin c → ℂ)

theorem CmE_ptZ (i : Fin a) : CmE (ptZ Xc Fc Cc zc ∘ Sum.inl) i = Cc i := by
  ext k k'; simp [CmE, Cm, ptZ]

theorem basisE_ptZ (i : Fin a) : basisE (ptZ Xc Fc Cc zc ∘ Sum.inl) i = bC Xc Fc i := by
  funext k m
  rcases k with r | r | s <;> simp [basisE, basisv, Xv, Fv, bC, ptZ, evV]

theorem evV_ibY_ptZ (t : IBPt prv d f) :
    evV (ptZ Xc Fc Cc zc ∘ Sum.inl) (ibY (b := b) t) = yC Xc Fc Cc t := by
  rw [evV_ibY, CmE_ptZ, basisE_ptZ]; rfl

theorem evV_yZ_ptZ (t : IBPt prv d f) :
    evV (ptZ Xc Fc Cc zc) (yZ (c := c) t) = yC Xc Fc Cc t := by
  rw [evV_yZ, evV_ibY_ptZ]

theorem evV_zZ_ptZ (t : IBPt prv d f) : evV (ptZ Xc Fc Cc zc) (zZ (b := b) t) = zc t := by
  funext m; simp [evV, zZ, ptZ]

end

/-- 具体的な `J` の係数の空間：番号 `i` に台をもち、第二ベクトルの結合が `span X` に入る係数。 -/
def WspC {n : ℕ} (y : IBPt prv d f → Fin b → ℂ) (Xi : Fin n → Fin b → ℂ) (i : Fin a) :
    Submodule ℂ (IBPt prv d f → ℂ) where
  carrier := {w | (∀ t : IBPt prv d f, t.1 ≠ i → w t = 0) ∧ ∑ t, w t • y t ∈ span ℂ (Set.range Xi)}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro w w' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun t ht => by simp [h1 t ht, h1' t ht], ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    exact add_mem h2 h2'
  smul_mem' := by
    rintro s w ⟨h1, h2⟩
    refine ⟨fun t ht => by simp [h1 t ht], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_sum]
    exact smul_mem _ _ h2

theorem recvSet_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (W W' : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (hW : ∀ u, dst u = g → W' u ≤ W u) :
    recvSet blk nxt lc uo vsc dst y z W' t3i g3 g ⊆ recvSet blk nxt lc uo vsc dst y z W t3i g3 g := by
  rintro x (((h | h) | h) | ⟨u, hu, w, hw, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨u, hu, w, hW u hu hw, rfl⟩

/-- **具体的な受け手の条件から `S_r`。** -/
theorem intbasis_concrete {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFc : ∀ u : IBPt prv d f, ∃ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ),
      (Cc u.1).det ≠ 0 ∧ (Cc (nxt u.1)).det ≠ 0 ∧
      span ℂ (Set.range (bC (prv := prv) Xc Fc u.1)) ⊔ span ℂ (Set.range (bC (prv := prv) Xc Fc (nxt u.1))) = ⊤)
    (hcc : ∀ g, ∃ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ)
      (zc : IBPt prv d f → Fin c → ℂ),
      (∀ u : IBPt prv d f, dst u = g → (Cc u.1).det ≠ 0 ∧ (Cc (nxt u.1)).det ≠ 0 ∧
        LinearIndependent ℂ (bC (prv := prv) Xc Fc u.1)) ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC Xc Fc Cc) zc
        (fun u => WspC (yC Xc Fc Cc) (Xc u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine intbasisZ_generic hN hc hpn lc uo vsc dst hdist hdst t3i g3 (fun u => ?_) (fun g => ?_)
  · obtain ⟨Xc, Fc, Cc, h1, h2, h3⟩ := hFc u
    refine ⟨ptZ Xc Fc Cc (fun _ _ => 0), ?_⟩
    simp_rw [evV_yZ]
    refine hF_of_basis _ nxt u.1 (by rwa [CmE_ptZ]) (by rwa [CmE_ptZ]) ?_
    rw [basisE_ptZ, basisE_ptZ]; exact h3
  · obtain ⟨Xc, Fc, Cc, zc, hreg, hsp⟩ := hcc g
    refine ⟨ptZ Xc Fc Cc zc, ?_⟩
    have hy : (fun t => evV (ptZ Xc Fc Cc zc) (yZ (c := c) t)) = yC Xc Fc Cc :=
      funext (evV_yZ_ptZ Xc Fc Cc zc)
    have hz : (fun t => evV (ptZ Xc Fc Cc zc) (zZ (b := b) t)) = zc :=
      funext (evV_zZ_ptZ Xc Fc Cc zc)
    rw [hy, hz, eq_top_iff, ← hsp]
    apply span_mono
    apply recvSet_mono
    intro u hu w ⟨hw0, hwX⟩
    obtain ⟨h1, h2, h3⟩ := hreg u hu
    rw [WspAt_wZ]
    refine mem_WspAt _ nxt u (by rwa [CmE_ptZ]) (by rwa [CmE_ptZ]) (by rwa [basisE_ptZ]) w hw0 ?_
    simp_rw [evV_ibY_ptZ, basisE_ptZ]
    exact hwX

end RectangularH3.DuetU2
