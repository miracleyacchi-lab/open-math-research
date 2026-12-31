import DuetU2.ReceiverQuot
import DuetU2.Lemma85

/-!
# 補題8.5 の列族を受け手の商に埋め込む

受け手 `g` の商（`recv_of_quot` の `hspan`）では、通常列 `P y_t ⊗ Q z_t` と
`J` の列 `P jvec(u, w) ⊗ Q z_u`（`dst u = g`、`w ∈ W_u`）を使う。同じ番号・同じ `lc` をもつ `P` 点の組 `e` が

* `uo (e h) = s h`、`vsc (e h) = vv h`、`P y_{e h} = Y h`、`Q z_{e h} = ζ h`、
* 各点に通常列がこの受け手に送られ、
* 補題8.5 の係数空間 `W ⊆ ℂ^p` の元を組の最初の `p` 点に置いた係数がどの `W_{e h}` にも入る

なら、補題8.5 の列族 (69) の張る空間は受け手の列の張る空間に含まれる（`group_embed`）。
`J` の列には対角項がないが、その差は通常列 `Y_h ⊗ ζ_h` の倍なので吸収される。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/-- 組の最初の `p` 点に係数を置く。 -/
def wext {p Pn : ℕ} (hp : p ≤ Pn) (e : Fin Pn → ι) (w0 : Fin p → ℂ) : ι → ℂ :=
  fun t => ∑ j : Fin p, if e (Fin.castLE hp j) = t then w0 j else 0

theorem wext_mem {p Pn : ℕ} (hp : p ≤ Pn) (e : Fin Pn → ι) : wext hp e (0 : Fin p → ℂ) = 0 := by
  funext t; simp [wext]

/-- 受け手の商での `J` の列の第二因子。 -/
theorem P_jvec_group {k p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ)
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (w0 : Fin p → ℂ) (h : Fin Pn) :
    Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0)) =
      ∑ j : Fin p, (if Fin.castLE hp j = h then 0 else
        w0 j * ((vv (Fin.castLE hp j) - vv h) / (s (Fin.castLE hp j) - s h))) • Y (Fin.castLE hp j) := by
  classical
  simp only [jvec, Matrix.mulVec_sum, Matrix.mulVec_smul, wext]
  have e1 : ∀ t : ι, (if t ≠ e h ∧ lc t = lc (e h) then
      (∑ j : Fin p, if e (Fin.castLE hp j) = t then w0 j else 0) * ((vsc t - vsc (e h)) / (uo t - uo (e h)))
      else 0) • Pm.mulVec (y t) =
      ∑ j : Fin p, if e (Fin.castLE hp j) = t then
        (if t ≠ e h ∧ lc t = lc (e h) then w0 j * ((vsc t - vsc (e h)) / (uo t - uo (e h))) else 0) •
          Pm.mulVec (y t) else 0 := by
    intro t
    split_ifs with hA
    · rw [sum_mul, sum_smul]
      refine sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    · simp
  rw [sum_congr rfl (fun t _ => e1 t), sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_ite_eq]
  simp only [mem_univ, if_true, hY, hs, hv]
  congr 1
  have hiff : (e (Fin.castLE hp j) ≠ e h ∧ lc (e (Fin.castLE hp j)) = lc (e h)) ↔ ¬ Fin.castLE hp j = h :=
    ⟨fun hh => fun h' => hh.1 (by rw [h']), fun hh => ⟨fun h' => hh (he h'), hlc _ _⟩⟩
  by_cases hj : Fin.castLE hp j = h
  · rw [if_pos hj, if_neg (fun hh => (hiff.mp hh) hj)]
  · rw [if_neg hj, if_pos (hiff.mpr hj)]

/-- **補題8.5 の列族の埋め込み。** -/
theorem group_embed {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, wext hp e w0 ∈ Wsp (e h)) :
    span ℂ (family69 hp s vv cc Y ζ W) ≤
      span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
  classical
  set R := ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))})
  have hT : ∀ h, tensor (Y h) (ζ h) ∈ span ℂ R := by
    intro h
    obtain ⟨k', hk, ht⟩ := ht3 h
    apply subset_span
    refine Or.inl ⟨k', hk, ?_⟩
    rw [ht, hY, hz]; rfl
  rw [span_le]
  rintro _ (⟨h, rfl⟩ | ⟨h, w0, hw0, rfl⟩)
  · exact hT h
  · have hJ : tens (Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0))) (Qm.mulVec (z (e h))) ∈ span ℂ R :=
      subset_span (Or.inr ⟨e h, hd h, wext hp e w0, hW w0 hw0 h, rfl⟩)
    set cd : ℂ := ∑ j : Fin p, if Fin.castLE hp j = h then w0 j * cc h else 0
    have heq : tensor (∑ j : Fin p, (w0 j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (ζ h) =
        tens (Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0))) (Qm.mulVec (z (e h))) +
          cd • tensor (Y h) (ζ h) := by
      rw [P_jvec_group hp lc uo vsc y Pm e he s vv Y hlc hs hv hY w0 h, hz]
      have hsplit : ∑ j : Fin p, (w0 j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j) =
          ∑ j : Fin p, (if Fin.castLE hp j = h then 0 else
            w0 j * ((vv (Fin.castLE hp j) - vv h) / (s (Fin.castLE hp j) - s h))) • Y (Fin.castLE hp j) +
            cd • Y h := by
        rw [show cd • Y h = ∑ j : Fin p, (if Fin.castLE hp j = h then w0 j * cc h else 0) • Y h from sum_smul,
          ← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        by_cases hj : Fin.castLE hp j = h
        · simp only [ratio, if_pos hj, zero_smul, zero_add]; rw [hj]
        · simp [ratio, hj]
      rw [hsplit]
      funext x1 x2
      simp [tensor, tens, add_mul, mul_assoc]
    rw [heq]
    exact add_mem hJ (smul_mem _ _ (hT h))

/-- **一つの組からの下界。** 補題8.5 の第二主張と合わせて、受け手の列の張る空間の次元は
`min (P (d+1)) (K l)` 以上。 -/
theorem group_lower {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, wext hp e w0 ∈ Wsp (e h)) {m : ℕ}
    (hm : m ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y ζ W))) :
    m ≤ finrank ℂ (span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))})) :=
  hm.trans (Submodule.finrank_mono (group_embed hp lc uo vsc dst y z Wsp t3i g3 g Pm Qm e he s vv cc Y ζ W
    hlc hs hv hY hz hd ht3 hW))

end RectangularH3.DuetU2
