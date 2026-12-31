import DuetU2.Lemma733Q

/-!
# 第7.79節・第8.45節 組ごとの η 極限

同じ番号の点を組に分け、組ごとに相異なる中心 `lc` を与え、傾きを `s_t = lc_t + η uo_t`、
速度を `V_t = η vv_t` とする（`vv_t` は組の行き先方向）。`η → 0` で関係の列 `-Σ pair1` は、
組をまたぐ項が消え、同じ組の中の差商 `(vv_j - vv_u)/(uo_j - uo_u)` だけが残る（論文の (69)）。
極限で（核との和で）全空間を張れば、ある `η ≠ 0` で補題7.33（`lemma733_quotK`）が使える。

多項式の枠組みに乗せるため、関係の列に組をまたぐ傾きの差の積 `D(η)`（`D(0) ≠ 0`）を掛ける。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 組をまたぐ対。 -/
noncomputable def crossP (lc : ι → ℂ) : Finset (ι × ι) := univ.filter (fun p => lc p.2 ≠ lc p.1)

/-- 傾きの差 `s_{p.2} - s_{p.1}`（`η` の一次式）。 -/
noncomputable def facP (lc uo : ι → ℂ) (p : ι × ι) : ℂ[X] :=
  C (lc p.2 - lc p.1) + X * C (uo p.2 - uo p.1)

/-- 組をまたぐ傾きの差の積。 -/
noncomputable def DP (lc uo : ι → ℂ) : ℂ[X] := ∏ p ∈ crossP lc, facP lc uo p

theorem DP_eval0 (lc uo : ι → ℂ) : (DP lc uo).eval 0 ≠ 0 := by
  rw [DP, eval_prod, prod_ne_zero_iff]
  intro p hp
  simp only [crossP, mem_filter] at hp
  simp [facP, sub_ne_zero.mpr hp.2]

/-- 関係の列（`D(η)` 倍）の一項。 -/
noncomputable def relTerm (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (uj : ι × ι) (ijk : Fin a × Fin b × Fin c) : ℂ[X] :=
  if uj.2 = uj.1 then 0 else
    if lc uj.2 = lc uj.1 then
      C (wm uj.1 uj.2 / (uo uj.2 - uo uj.1) *
        ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))) * DP lc uo
    else
      C (wm uj.1 uj.2 * ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))) * X *
        ∏ p ∈ (crossP lc).erase uj, facP lc uo p

/-- 極限（`η = 0`）の関係の列：同じ組の中の差商だけ。 -/
noncomputable def lim0 (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (ijk : Fin a × Fin b × Fin c) : ℂ :=
  ∑ uj : ι × ι, if uj.2 = uj.1 ∨ lc uj.2 ≠ lc uj.1 then 0 else
    wm uj.1 uj.2 / (uo uj.2 - uo uj.1) * ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))

theorem relTerm_eval0 (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (ijk : Fin a × Fin b × Fin c) :
    (∑ uj : ι × ι, relTerm lc uo vv y z wm uj ijk).eval 0 = (DP lc uo).eval 0 * lim0 lc uo vv y z wm ijk := by
  rw [eval_finsetSum, lim0, mul_sum]
  refine sum_congr rfl (fun uj _ => ?_)
  simp only [relTerm]
  by_cases h1 : uj.2 = uj.1
  · simp [h1]
  · by_cases h2 : lc uj.2 = lc uj.1
    · simp [h1, h2]; ring
    · simp [h1, h2]

theorem relTerm_eval (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (η : ℂ) (hη : η ≠ 0)
    (hfac : ∀ p ∈ crossP lc, (facP lc uo p).eval η ≠ 0) (ijk : Fin a × Fin b × Fin c) :
    (∑ uj : ι × ι, relTerm lc uo vv y z wm uj ijk).eval η =
      (DP lc uo).eval η * ∑ uj : ι × ι, pair1 (fun t => lc t + η * uo t) (fun t i => η * vv t i) y z wm
        uj.1 uj.2 ijk := by
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl (fun uj _ => ?_)
  obtain ⟨u, j⟩ := uj
  simp only [relTerm, pair1]
  by_cases h1 : j = u
  · simp [h1]
  · simp only [h1, if_false]
    by_cases h2 : lc j = lc u
    · simp only [h2, if_true, eval_mul, eval_C]
      have e : lc u + η * uo j - (lc u + η * uo u) = η * (uo j - uo u) := by ring
      rw [e]
      by_cases h3 : uo j - uo u = 0
      · simp [h3]
      · field_simp
    · simp only [h2, if_false, eval_mul, eval_C, eval_X]
      have hmem : (u, j) ∈ crossP lc := by simp [crossP, h2]
      have hD : (DP lc uo).eval η = (facP lc uo (u, j)).eval η *
          (∏ p ∈ (crossP lc).erase (u, j), facP lc uo p).eval η := by
        rw [DP, ← mul_prod_erase _ _ hmem, eval_mul]
      have hf := hfac _ hmem
      have e : (facP lc uo (u, j)).eval η = lc j + η * uo j - (lc u + η * uo u) := by
        simp [facP]; ring
      rw [hD, ← e]
      field_simp

/-- 比例した列は同じ空間を張る。 -/
theorem span_range_smul {κ E : Type*} [AddCommGroup E] [Module ℂ E] (r : ℂ) (hr : r ≠ 0) (f : κ → E) :
    span ℂ (Set.range fun k => r • f k) = span ℂ (Set.range f) := by
  apply le_antisymm
  · rw [span_le]; rintro _ ⟨k, rfl⟩; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · rw [span_le]; rintro _ ⟨k, rfl⟩
    have : f k = r⁻¹ • (r • f k) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [this]; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)

/-- **組ごとの η 極限による補題7.33。** -/
theorem group_limit {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ)
    (h5 : ∀ k u j, j ≠ u → wm5 k u j ≠ 0 → blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))
    (lam5 : κ5 → ι → Fin a → ℂ) (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan0 : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k => lim0 lc uo vv y z (wm5 k))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  set E := Fin a × Fin b × Fin c → ℂ
  set Kr := LinearMap.ker (PiQ (K := K) (ℓ := ℓ) P Q)
  let B := Module.finBasis ℂ Kr
  let T3v : κ3 → E := fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)
  let V : (Fin (finrank ℂ Kr) ⊕ κ3 ⊕ κ5) → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun r ijk => C ((B r : E) ijk)) (Sum.elim (fun k ijk => C (T3v k ijk))
      (fun k ijk => ∑ uj : ι × ι, relTerm lc uo vv y z (wm5 k) uj ijk))
  -- 悪い η
  let Sbad : Finset ℂ := univ.image (fun p : ι × ι => (lc p.1 - lc p.2) / (uo p.2 - uo p.1))
  obtain ⟨η, hηS, hη0, hrk⟩ := exists_finrank_span_ge_of_limit V V (fun _ => 0) (fun _ _ => by simp) Sbad
  have hgood : ∀ u j, (lc j ≠ lc u ∨ uo j ≠ uo u) → lc j + η * uo j - (lc u + η * uo u) ≠ 0 := by
    intro u j hd he
    by_cases hu : uo j - uo u = 0
    · have : lc j = lc u := by linear_combination he - η * hu
      rcases hd with hd | hd
      · exact hd this
      · exact hd (sub_eq_zero.mp hu)
    · apply hηS
      refine mem_image.mpr ⟨(u, j), mem_univ _, ?_⟩
      field_simp
      linear_combination -he
  have hfac : ∀ p ∈ crossP lc, (facP lc uo p).eval η ≠ 0 := by
    intro p hp
    simp only [crossP, mem_filter] at hp
    have := hgood p.1 p.2 (Or.inl hp.2)
    simpa [facP, show lc p.2 + η * uo p.2 - (lc p.1 + η * uo p.1) =
      lc p.2 - lc p.1 + η * (uo p.2 - uo p.1) by ring] using this
  have hDη : (DP lc uo).eval η ≠ 0 := by
    rw [DP, eval_prod, prod_ne_zero_iff]; exact hfac
  -- 極限が張ること
  have hB : span ℂ (Set.range fun r => (B r : E)) = Kr := by
    have : Set.range (fun r => (B r : E)) = Kr.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hlim : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval 0) = ⊤ := by
    have hr : Set.range (fun k => fun ijk => (V k ijk).eval 0) =
        Set.range (fun r => (B r : E)) ∪ (Set.range T3v ∪
          Set.range (fun k => (DP lc uo).eval 0 • lim0 lc uo vv y z (wm5 k))) := by
      ext v; simp only [Set.mem_union, Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        rcases k with r | k | k
        · exact Or.inl ⟨r, by funext ijk; simp [V]⟩
        · exact Or.inr (Or.inl ⟨k, by funext ijk; simp [V]⟩)
        · exact Or.inr (Or.inr ⟨k, by funext ijk; simp [V, relTerm_eval0]⟩)
      · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨Sum.inl r, by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inl k), by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inr k), by funext ijk; simp [V, relTerm_eval0]⟩
    rw [hr, span_union, span_union, hB, span_range_smul _ (DP_eval0 lc uo), ← span_union]
    exact hspan0
  have hfull : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval η) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hlim, finrank_top] at hrk
    exact hrk
  -- η での補題7.33
  refine lemma733_quotK (N := N) hN blk nxt (fun t => lc t + η * uo t) (fun t i => η * vv t i) y z P Q hQ hYg hZg
    (fun u => ?_) t3i u3 wm5 (fun k u j hju hw => ?_) lam5 γ5 β5 hrel ?_
  · rw [eq_top_iff, ← hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    rintro j (rfl | ⟨hb, hd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · obtain ⟨hb, hd⟩ := h5 k u j hju hw
    exact ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · rw [eq_top_iff, ← hfull, span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with r | k | k
    · apply mem_sup_left
      simp only [V, Sum.elim_inl, eval_C]
      exact (B r).2
    · apply mem_sup_right
      apply subset_span
      left; exact ⟨k, by funext ijk; simp [V, T3v]⟩
    · apply mem_sup_right
      show (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) ∈ _
      have : (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) =
          (-(DP lc uo).eval η) • (fun ijk => -∑ uj : ι × ι, pair1 (fun t => lc t + η * uo t)
            (fun t i => η * vv t i) y z (wm5 k) uj.1 uj.2 ijk) := by
        funext ijk
        simp only [V, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [relTerm_eval lc uo vv y z (wm5 k) η hη0 hfac]; ring
      rw [this]
      exact smul_mem _ _ (subset_span (Or.inr ⟨k, rfl⟩))

end RectangularH3.DuetU2
