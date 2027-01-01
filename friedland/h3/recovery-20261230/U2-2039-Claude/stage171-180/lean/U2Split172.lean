import U2Split171
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- GroupLimit.group_limit with velocities v + η vv, allowing
    exceptional points with a nonzero constant velocity in several directions. -/
theorem split172 {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (lc uo : ι → ℂ) (v vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ)
    (same : ∀ k u j, wm5 k u j ≠ 0 → lc j = lc u → v j = v u)
    (h5 : ∀ k u j, j ≠ u → wm5 k u j ≠ 0 → blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))
    (lam5 : κ5 → ι → Fin a → ℂ) (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan0 : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k => limit171 lc uo v vv y z (wm5 k))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  set E := Fin a × Fin b × Fin c → ℂ
  set Kr := LinearMap.ker (PiQ (K := K) (ℓ := ℓ) P Q)
  let B := Module.finBasis ℂ Kr
  let T3v : κ3 → E := fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)
  let V : (Fin (finrank ℂ Kr) ⊕ κ3 ⊕ κ5) → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun r ijk => C ((B r : E) ijk)) (Sum.elim (fun k ijk => C (T3v k ijk))
      (fun k ijk => affine171 lc uo v vv y z (wm5 k) ijk))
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
          Set.range (fun k => (DP lc uo).eval 0 • limit171 lc uo v vv y z (wm5 k))) := by
      ext v; simp only [Set.mem_union, Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        rcases k with r | k | k
        · exact Or.inl ⟨r, by funext ijk; simp [V]⟩
        · exact Or.inr (Or.inl ⟨k, by funext ijk; simp [V]⟩)
        · exact Or.inr (Or.inr ⟨k, by funext ijk; exact (zero171 lc uo v vv y z (wm5 k) (same k) ijk).symm⟩)
      · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨Sum.inl r, by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inl k), by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inr k), by funext ijk; exact zero171 lc uo v vv y z (wm5 k) (same k) ijk⟩
    rw [hr, span_union, span_union, hB, span_range_smul _ (DP_eval0 lc uo), ← span_union]
    exact hspan0
  have hfull : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval η) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hlim, finrank_top] at hrk
    exact hrk
  -- η での補題7.33
  refine lemma733_quotK (N := N) hN blk nxt (fun t => lc t + η * uo t) (fun t i => v t i + η * vv t i) y z P Q hQ hYg hZg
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
            (fun t i => v t i + η * vv t i) y z (wm5 k) uj.1 uj.2 ijk) := by
        funext ijk
        simp only [V, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [lift171 lc uo v vv y z (wm5 k) η hη0 (same k) hfac]; ring
      rw [this]
      exact smul_mem _ _ (subset_span (Or.inr ⟨k, rfl⟩))


#print axioms split172
end
end RectangularH3.U2Jan
