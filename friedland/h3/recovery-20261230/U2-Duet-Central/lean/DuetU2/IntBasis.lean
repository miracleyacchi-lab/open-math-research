import DuetU2.GenericReceiver2

/-!
# 第8.44節 交わりの基底によるパラメータ表示

第8.44節では第二空間に部分空間 `U_i`（`dim M_i`）を取り、隣り合う `U_i ∩ U_{i+1}` を指定する。
ここではこれを多項式で表す。各辺 `i`（番号 `i` と `nxt i` の間）に交わりの基底 `X_{i,r}`（`r < d_i`）、
各番号に自由なベクトル `F_{i,s}`（`s < f_i`）を変数として取り、番号 `i` の点 `M_i = d_i + d_{prv i} + f_i` 個の
第二ベクトルを、基底 `(X_i, X_{prv i}, F_i)` の一般の係数行列 `C_i` による結合とする：

  `y_t = Σ_k (C_i)_{t k} basis_k`。

すると `ker F_i` に入る係数ベクトルは余因子で多項式として書ける：
`w^r = det(C_{nxt i}) · adj(C_i)_{(X_i,r), ·}`、`Σ_t w^r_t y_t = det C_i det C_{nxt i} X_{i,r}`
`= Σ_t det(C_i) adj(C_{nxt i})_{(X_i,r), t} y_t`（`kernel_identity`）。
これを `receiver_generic2` に入れると、各受け手の条件をそれぞれ一点で示せばよい（`intbasis_generic`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule

set_option linter.unusedSectionVars false

variable {a b : ℕ} (prv : Fin a → Fin a) (d f : Fin a → ℕ)

/-- 番号 `i` の点のラベル：`X_i`、`X_{prv i}`、`F_i`。 -/
abbrev Lab (i : Fin a) := Fin (d i) ⊕ Fin (d (prv i)) ⊕ Fin (f i)

/-- 変数：`X` の成分、`F` の成分、係数行列の成分。 -/
abbrev IBVar (b : ℕ) := (Σ i : Fin a, Fin (d i) × Fin b) ⊕ (Σ i : Fin a, Fin (f i) × Fin b) ⊕
  (Σ i : Fin a, Lab prv d f i × Lab prv d f i)

/-- 点：番号とラベルの組。 -/
abbrev IBPt := Σ i : Fin a, Lab prv d f i

variable {prv d f}

/-- 交わりの基底ベクトル。 -/
noncomputable def Xv (i : Fin a) (r : Fin (d i)) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => MvPolynomial.X (Sum.inl ⟨i, (r, m)⟩)

/-- 自由なベクトル。 -/
noncomputable def Fv (i : Fin a) (s : Fin (f i)) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => MvPolynomial.X (Sum.inr (Sum.inl ⟨i, (s, m)⟩))

/-- 番号 `i` の基底。 -/
noncomputable def basisv (i : Fin a) : Lab prv d f i → Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  Sum.elim (Xv i) (Sum.elim (Xv (prv i)) (Fv i))

/-- 係数行列。 -/
noncomputable def Cm (i : Fin a) : Matrix (Lab prv d f i) (Lab prv d f i) (MvPolynomial (IBVar prv d f b) ℂ) :=
  fun k k' => MvPolynomial.X (Sum.inr (Sum.inr ⟨i, (k, k')⟩))

/-- 点の第二ベクトル。 -/
noncomputable def ibY (t : IBPt prv d f) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => ∑ k, Cm t.1 t.2 k * basisv t.1 k m

/-- `ker F_i` の係数ベクトル。 -/
noncomputable def wv (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (IBVar prv d f b) ℂ := fun t =>
  if h : t.1 = u.1 then (Cm (b := b) (nxt u.1)).det * adjugate (Cm (b := b) u.1) (Sum.inl r) (h ▸ t.2) else 0

/-- 次の番号のラベル（`X_i` は `nxt i` では `X_{prv (nxt i)}`）。 -/
def labNext {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (i : Fin a) (r : Fin (d i)) : Lab prv d f (nxt i) :=
  Sum.inr (Sum.inl (Fin.cast (by rw [hpn i]) r))

/-- 右辺の係数ベクトル。 -/
noncomputable def cfv {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (IBVar prv d f b) ℂ := fun t =>
  if h : t.1 = nxt u.1 then
    (Cm (b := b) u.1).det * adjugate (Cm (b := b) (nxt u.1)) (labNext hpn u.1 r) (h ▸ t.2) else 0

theorem Xv_cast (j i : Fin a) (h : j = i) (r : Fin (d i)) :
    Xv (b := b) (f := f) (prv := prv) j (Fin.cast (by rw [h]) r) = Xv i r := by
  subst h; rfl

/-- 余因子の恒等式：`Σ_k adj(C)_{l k} Σ_{k'} C_{k k'} B_{k'} = det C · B_l`。 -/
theorem adj_sum {L R : Type*} [Fintype L] [DecidableEq L] [CommRing R]
    (C : Matrix L L R) (B : L → R) (l : L) :
    ∑ k, adjugate C l k * ∑ k', C k k' * B k' = C.det * B l := by
  have h := congrFun (congrFun (adjugate_mul C) l)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp

theorem wv_self (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) (k : Lab prv d f u.1) :
    wv (b := b) nxt u r ⟨u.1, k⟩ = (Cm (b := b) (nxt u.1)).det * adjugate (Cm (b := b) u.1) (Sum.inl r) k := by
  simp [wv]

theorem cfv_self {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1))
    (k : Lab prv d f (nxt u.1)) :
    cfv (b := b) hpn u r ⟨nxt u.1, k⟩ =
      (Cm (b := b) u.1).det * adjugate (Cm (b := b) (nxt u.1)) (labNext hpn u.1 r) k := by
  simp [cfv]

/-- **核の恒等式。** -/
theorem kernel_identity {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) (m : Fin b) :
    ∑ t, wv nxt u r t * ibY t m = ∑ t, cfv (b := b) hpn u r t * ibY t m := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  rw [sum_eq_single u.1 (fun j _ hj => by simp [wv, hj]) (by simp)]
  rw [sum_eq_single (nxt u.1) (fun j _ hj => by simp [cfv, hj]) (by simp)]
  simp_rw [wv_self, cfv_self, ibY, mul_assoc]
  rw [← mul_sum, ← mul_sum, adj_sum, adj_sum]
  simp only [basisv, labNext, Sum.elim_inl, Sum.elim_inr]
  rw [Xv_cast _ _ (hpn u.1)]
  ring

theorem wv_supp (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) (t : IBPt prv d f) :
    wv (b := b) nxt u r t ≠ 0 → t.1 = u.1 := by
  intro h; by_contra h'; exact h (by simp [wv, h'])

theorem cfv_supp {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) (t : IBPt prv d f) :
    cfv (b := b) hpn u r t ≠ 0 → t.1 = nxt u.1 := by
  intro h; by_contra h'; exact h (by simp [cfv, h'])

/-- **交わりの基底によるパラメータ表示での同時選択。** 各 `u` の `F_i` の全射性と各受け手の条件が、
それぞれパラメータのどこか一点で成り立てば `S_r`。 -/
theorem intbasis_generic {c N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (zP : IBPt prv d f → Fin c → MvPolynomial (IBVar prv d f b) ℂ)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFpt : ∀ u : IBPt prv d f, ∃ x : IBVar prv d f b → ℂ,
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {j : IBPt prv d f | j.1 = u.1}) ⊔
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {t : IBPt prv d f | t.1 = nxt u.1}) = ⊤)
    (hcpt : ∀ g, ∃ x : IBVar prv d f b → ℂ, span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (fun t => evV x (ibY (b := b) t))
      (fun t => evV x (zP t)) (WspAt (nw := fun u => d u.1) (wv nxt) x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) :=
  receiver_generic2 hN hc Sigma.fst nxt lc uo vsc dst ibY zP hdist hdst
    (nw := fun u => d u.1) (wv nxt) (cfv hpn) (fun u r t h => wv_supp nxt u r t h)
    (fun u r t h => cfv_supp hpn u r t h) (fun u r m => kernel_identity hpn u r m) t3i g3 hFpt hcpt

end RectangularH3.DuetU2
