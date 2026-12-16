import A4TrimExact
import A4MixedEnd
import A4MixedLeft
import A4MixedRight

/-! The four residue classes in the second long gap. -/
namespace RectangularH3.OneSided.Twin.Mixed
noncomputable section

theorem four_plus_one (n : ℕ) (hn : 0<n) :
    GridSpan 4 (4*n+1) (4*n+1+4) (2*(4*n+1)+2) := by
  let P := OneTail (Fin n)
  let i₀ : Fin n := ⟨0,hn⟩
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective _)
  have hb : Fintype.card P = 4*n+1 := by
    simp [P,OneTail,Wide,Quad,Fintype.card_sum,Fintype.card_prod];omega
  let eq : P ≃ Option (Fin 2 × Fin (2*n)) := Fintype.equivOfCardEq (by
    rw [hb,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega)
  have hw := h_witness_reindex eq oddColor s oddHParam
    (odd_h_witness _ (hs.comp eq.symm.optionCongr.injective))
  let anchor : PairIdx → Labels P := fun k => .inl (cell k.1 k.2 i₀)
  have hinj : Function.Injective anchor := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h0 : (a,b,i₀) = (c,d,i₀) := Sum.inl.inj (Sum.inl.inj h)
    exact congrArg (fun p : Quad (Fin n) => (p.1,p.2.1)) h0
  refine grid_of_mix hb g tag weight anchor hinj (fun _ => rfl) (fun _ _ => rfl)
    (oddColor ∘ eq) ?_ s hs lam hl ?_ ⟨_,hw⟩
  · intro d; exact ⟨eq.symm (some (d,⟨0,by omega⟩)),by simp [oddColor]⟩
  · intro w
    fin_cases w
    · exact open_kills _ _ _ _ _ _ ⟨_,left i₀ s hs lam hl⟩
    · exact open_kills _ _ _ _ _ _ ⟨_,right i₀ s hs lam hl⟩

theorem second_gap_all (b : ℕ) (hb : 4≤b) :
    GridSpan 4 b (b+4) (expected 4 b (b+4)) := by
  by_cases hd : b%4=1
  · rw [second_gap_rank b hb]
    let n := b / 4
    have he : b=4*n+1 := by omega
    rw [he]
    exact four_plus_one n (by omega)
  · exact Trim.second_gap_except_one b hb hd

#print axioms four_plus_one
#print axioms second_gap_all
end
end RectangularH3.OneSided.Twin.Mixed
