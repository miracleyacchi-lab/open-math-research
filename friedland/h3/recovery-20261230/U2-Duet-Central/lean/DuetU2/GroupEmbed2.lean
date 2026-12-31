import DuetU2.GroupEmbed
import DuetU2.Fill

/-!
# 組の係数を番号全体に延ばした版と、通常列による補充で全体に達する条件

* `J` の列 `jvec(u, w)` は `w` の、`u` と同じ `lc` をもつ点での値にしかよらない（`jvec_congr`）。
  第8.45節の核 `(T_A w, T_B w, 0)` のように、係数が同じ番号の別の組にも値をもってよい（`group_embed'`）。
* 先に取った列の張る空間 `S0` に、通常列を一本ずつ選ぶ枠 `D α` から補題6.24 で代表を選ぶと、
  `dim S0 + #枠 - e ≥ 全次元` なら全体を張る（`fill_top`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

theorem jvec_congr (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) (w w' : ι → ℂ)
    (h : ∀ t, lc t = lc u → w t = w' t) : jvec lc uo vsc y u w = jvec lc uo vsc y u w' := by
  unfold jvec
  refine sum_congr rfl (fun t _ => ?_)
  split_ifs with ht
  · rw [h t ht.2]
  · rfl

/-- **係数が番号の他の組にも値をもつ版。** -/
theorem group_embed' {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, ∃ w ∈ Wsp (e h), ∀ t, lc t = lc (e h) → w t = wext hp e w0 t) :
    span ℂ (family69 hp s vv cc Y ζ W) ≤
      span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
  -- `Wsp` を `wext` を含むように広げても `J` の列の集合は変わらない
  let Wsp' : ι → Submodule ℂ (ι → ℂ) := fun u =>
    Wsp u ⊔ span ℂ {w' | ∃ w ∈ Wsp u, ∀ t, lc t = lc u → w t = w' t}
  have hbig := group_embed hp lc uo vsc dst y z Wsp' t3i g3 g Pm Qm e he s vv cc Y ζ W hlc hs hv hY hz hd ht3
    (fun w0 hw0 h => by
      obtain ⟨w, hw, hwt⟩ := hW w0 hw0 h
      exact mem_sup_right (subset_span ⟨w, hw, hwt⟩))
  refine hbig.trans (span_le.mpr ?_)
  rintro x (hx | ⟨u, hu, w', hw', rfl⟩)
  · exact subset_span (Or.inl hx)
  · -- `w'` を `Wsp u` の元と `lc u` 上で一致させる
    have hJ : ∀ w' ∈ Wsp' u, tens (Pm.mulVec (jvec lc uo vsc y u w')) (Qm.mulVec (z u)) ∈
        span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
          {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
      intro w' hw'
      let L : (ι → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) :=
        (tensL1 (Qm.mulVec (z u))).comp (Pm.mulVecLin.comp (jvecL lc uo vsc y u))
      have hL : ∀ v, L v = tens (Pm.mulVec (jvec lc uo vsc y u v)) (Qm.mulVec (z u)) := fun v => rfl
      suffices hle : Wsp' u ≤ (span ℂ _).comap L by rw [← hL]; exact hle hw'
      refine sup_le ?_ (span_le.mpr ?_)
      · intro w hw; rw [mem_comap, hL]; exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)
      · rintro v ⟨w, hw, hwv⟩
        rw [SetLike.mem_coe, mem_comap, hL, ← jvec_congr lc uo vsc y u w v hwv]
        exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)
    exact hJ w' hw'

/-- **補充で全体に達する。** -/
theorem fill_top {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S0 : Submodule ℂ E) {A : Type*} [Fintype A] [DecidableEq A] (D : A → Set E)
    (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I : Finset A, I.card ≤ finrank ℂ ↥((I.sup fun α => span ℂ (D α)).map S0.mkQ) + e)
    (htot : finrank ℂ E + e ≤ finrank ℂ S0 + Fintype.card A) :
    ∃ dd : A → E, (∀ α, dd α ∈ D α) ∧ S0 ⊔ span ℂ (Set.range dd) = ⊤ := by
  obtain ⟨dd, hdd, hcard⟩ := fill_slots S0 D hD e hcond
  refine ⟨dd, hdd, ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := finrank_map_mkQ_add S0 (span ℂ (Set.range dd))
  rw [sup_comm] at h1
  have h2 := Submodule.finrank_le (S0 ⊔ span ℂ (Set.range dd))
  omega

end RectangularH3.DuetU2
