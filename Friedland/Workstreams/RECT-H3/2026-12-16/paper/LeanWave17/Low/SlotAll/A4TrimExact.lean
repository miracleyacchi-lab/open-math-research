import A4TrimThird
import A4TrimSpare
import A4SlotEven

namespace RectangularH3.OneSided.Twin.Trim
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem corner_slot (e : Fin 2 × Fin 2 ≃ Fin 4)
    (s : Option (Three T) → ℂ) (hs : Function.Injective s)
    (lam : Three T → ℂ) (hl : Function.Injective lam) :
    SlotClears group3 (assignment e) (e (1,1)) s lam (tails 1 y3) := by
  intro f h₀ h₁ h₂
  have hg : group3 (T:=T) = wideGroup g3 := by
    funext p; cases p <;> rfl
  rw [hg] at h₀ h₁ h₂
  refine spare_clear f lam hl ?_ (fun d => h₀ d none rfl) (fun d => h₁ d none rfl)
  refine receiver 1 1 (s ∘ keep) (hs.comp keep_inj) (lam ∘ Sum.inl)
    (hl.comp (fun i j h => Sum.inl.inj h)) (f ∘ Sum.inl) ?_ ?_ ?_
  · intro d i
    exact (core_first d 1 g3 y3 (1,1,i) f).symm.trans
      (h₀ d (some (.inl (1,1,i))) rfl)
  · intro d i
    exact (core_second d 1 g3 y3 (1,1,i) f lam).symm.trans
      (h₁ d (some (.inl (1,1,i))) rfl)
  · intro d i
    exact (core_third d 1 1 g3 y3 i f s).symm.trans
      (h₂ d (some (.inl (1,1,i))) rfl)

theorem four_plus_three (n : ℕ) (hn : 0<n) :
    GridSpan 4 (4*n+3) (4*n+3+4) (2*(4*n+3)+2) := by
  let P := Three (Fin n)
  let e : Fin 2 × Fin 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let se := Fintype.equivFin (Option (Full (Fin n)))
  let s₀ (j : Option (Full (Fin n))) : ℂ := (se j).val
  have hs₀ : Function.Injective s₀ := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  let lam₀ := s₀ ∘ some
  have hl₀ : Function.Injective lam₀ := hs₀.comp (Option.some_injective _)
  let s : Option P → ℂ := s₀ ∘ embed
  let lam : P → ℂ := lam₀ ∘ inc
  have hs : Function.Injective s := hs₀.comp embed_inj
  have hl : Function.Injective lam := hl₀.comp inc_inj
  have hb : Fintype.card P = 4*n+3 := by
    simp [P,Three,Wide,Quad,Fintype.card_sum,Fintype.card_prod];omega
  let eq : P ≃ Option (Fin 2 × Fin (2*n+1)) := Fintype.equivOfCardEq (by
    rw [hb,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega)
  have hw := h_witness_reindex eq oddColor s oddHParam
    (odd_h_witness _ (hs.comp eq.symm.optionCongr.injective))
  refine grid_of_slots hb group3 (assignment e) ?_ (oddColor ∘ eq) ?_ s hs lam hl ?_
    ⟨_,hw⟩
  · intro k
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective k
    exact ⟨.inl (.inl (u,w,⟨0,hn⟩)),rfl⟩
  · intro d; exact ⟨eq.symm (some (d,0)),by simp [oddColor]⟩
  · intro k
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective k
    by_cases h : (u,w)=((1,1) : Fin 2 × Fin 2)
    · rw [h]
      exact slot_open _ _ _ _ _ ⟨tails 1 y3,corner_slot e s hs lam hl⟩
    · exact slot_open _ _ _ _ _ ⟨restrictQ w,full_slot u w h e s₀ hs₀ lam₀ hl₀⟩

theorem second_gap_except_one (b : ℕ) (hb : 4≤b) (hd : b%4≠1) :
    GridSpan 4 b (b+4) (expected 4 b (b+4)) := by
  by_cases he : 2 ∣ b
  · exact second_gap_even b hb he
  rw [second_gap_rank b hb]
  let n := b / 4
  have he : b = 4*n+3 := by omega
  rw [he]
  exact four_plus_three n (by omega)

#print axioms corner_slot
#print axioms second_gap_except_one
end
end RectangularH3.OneSided.Twin.Trim
