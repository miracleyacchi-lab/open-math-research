import MixedJointChart
import ComboReindex
import ComboAnchor
import FirstGapRank

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

def mixedAnchor {T : Type*} (i : T) : Fin 2 ⊕ Unit → MJ T :=
  Sum.elim (fun d => reg d.castSucc i) (fun _ => reg 2 i)

theorem mixed_anchor_score {T : Type*} (i : T) (k d : Fin 2 ⊕ Unit) :
    mixedMarks (mixedAnchor i k) d = if d=k then 1 else 0 := by
  rcases k with a | ⟨⟩
  · rcases d with b | ⟨⟩
    · fin_cases a <;> fin_cases b <;> simp [mixedMarks,mixedJoin,mixedAnchor,mark01,reg]
    · fin_cases a <;> simp [mixedMarks,mixedJoin,mixedAnchor,mark2,reg]
  · rcases d with b | ⟨⟩
    · fin_cases b <;> simp [mixedMarks,mixedJoin,mixedAnchor,mark01,reg]
    · simp [mixedMarks,mixedJoin,mixedAnchor,mark2,reg]

theorem b_mod_one_first_gap (q : ℕ) (hq : 0<q) :
    GridSpan 4 (3*q+1) (3*q+1+3) (2*(3*q+1)+1) := by
  classical
  let T := Fin q
  let b := 3*q+1
  let d : Type := Fin 2 ⊕ Unit
  let i₀ : T := ⟨0,hq⟩
  let _ : Nonempty T := ⟨i₀⟩
  let e : MC T ≃ Fin b := Fintype.equivOfCardEq (by simp [MC,Coord,b,T,Fintype.card_prod,Fintype.card_option])
  let lam₀ : MC T → ℂ := fun p => (e p).val
  have hl₀ : Function.Injective lam₀ := fun _ _ h => e.injective (Fin.ext (Nat.cast_injective h))
  obtain ⟨s₀,hs₀,hM,hN⟩ := mixed_slope_layout lam₀ hl₀
  have g₀ := mixed_two_piece_witnesses s₀ hs₀ lam₀ hl₀ hM hN
  let s := s₀ ∘ e.symm.optionCongr
  let lam := lam₀ ∘ e.symm
  let m := mixedMarks ∘ e.symm.optionCongr
  let anchor : d → Option (Fin b) := e.optionCongr ∘ mixedAnchor i₀
  let we : d ≃ Fin 3 := Fintype.equivOfCardEq (by simp [d,Fintype.card_sum])
  have hs : Function.Injective s := hs₀.comp e.symm.optionCongr.injective
  have hl : Function.Injective lam := hl₀.comp e.symm.injective
  have hm (k j : d) : m (anchor k) j = if we j=we k then 1 else 0 := by
    have he : e.symm.optionCongr (e.optionCongr (mixedAnchor i₀ k)) = mixedAnchor i₀ k := by
      rw [Equiv.optionCongr_symm]
      exact e.optionCongr.symm_apply_apply _
    simpa only [m,anchor,Function.comp_apply,he,Equiv.apply_eq_iff_eq] using mixed_anchor_score i₀ k j
  have hA : Function.Injective anchor := by
    intro i j hij
    by_contra h
    have he := (hm i i).symm.trans ((congrArg (fun a => m a i) hij).trans (hm j i))
    simp [we.injective.ne h] at he
  obtain ⟨color,hc,hh⟩ := h_any_parity_wave14 b (by omega) s hs
  exact four_first_gap_of_combo_marks we m anchor hA hm color hc s hs lam hl
    (combo_reindex e mixedMarks s₀ lam₀ g₀) hh

theorem a4_first_gap (b : ℕ) (hb : 4 ≤ b) :
    GridSpan 4 b (b+3) (expected 4 b (b+3)) := by
  by_cases h : b%3=1
  · rw [a4_first_gap_rank b (by omega)]
    let q := b/3
    have he : b=3*q+1 := by omega
    have hq : 0<q := by omega
    rw [he]
    exact b_mod_one_first_gap q hq
  · exact a4_first_gap_partial b hb (by omega)

#print axioms a4_first_gap
end
end RectangularH3.OneSided
