import A4SlotPair
import A4SlotEnd
import A4TwinExact

/-! Four balanced cores plus two ordinary labels. Each of the latter
owns a different receiver mark.  The spare at the end of each relation
supplies the other mark with the same direct test, with sign reversed. -/
namespace RectangularH3.OneSided.Twin
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def evMark (e : Fin 2 × Fin 2 ≃ Fin 4) : Labels (EvenTail T) → Fin 4 :=
  Sum.elim (Sum.elim (fun p => e (p.1,p.2.1)) (fun d => e (d,0))) (fun d => e (d,1))

theorem ev_clear (u w : Fin 2) (e : Fin 2 × Fin 2 ≃ Fin 4)
    (s : Option (EvenTail T) → ℂ) (hs : Function.Injective s)
    (lam : EvenTail T → ℂ) (hl : Function.Injective lam) :
    SlotClears (wideGroup id) (evMark e) (e (u,w)) s lam (fill w) := by
  intro f h₀ h₁ h₂
  have he : evMark (T:=T) e (pick u (extra u w)) = e (u,w) := by
    fin_cases w <;> rfl
  refine tail_clear u w f lam hl ?_ (h₀ u _ he) (h₁ u _ he)
  refine receiver u w (s ∘ keep) (hs.comp keep_inj) (lam ∘ Sum.inl)
    (hl.comp (fun i j h => Sum.inl.inj h)) (f ∘ Sum.inl) ?_ ?_ ?_
  · intro d i
    exact (core_first d w id (fun _ _ => 1) (u,w,i) f).symm.trans
      (h₀ d (some (.inl (u,w,i))) rfl)
  · intro d i
    exact (core_second d w id (fun _ _ => 1) (u,w,i) f lam).symm.trans
      (h₁ d (some (.inl (u,w,i))) rfl)
  · intro d i
    exact (core_third d u w id (fun _ _ => 1) i f s).symm.trans
      (h₂ d (some (.inl (u,w,i))) rfl)

theorem four_plus_two (n : ℕ) (hn : 0<n) :
    GridSpan 4 (4*n+2) (4*n+2+4) (2*(4*n+2)+2) := by
  let P := EvenTail (Fin n)
  let e : Fin 2 × Fin 2 ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let se := Fintype.equivFin (Option P)
  let s (j : Option P) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ h => se.injective (Fin.ext (Nat.cast_injective h))
  let lam : P → ℂ := s ∘ some
  have hl : Function.Injective lam := hs.comp (Option.some_injective P)
  have hb : Fintype.card P = 4*n+2 := by
    simp [P,EvenTail,Wide,Quad,Fintype.card_sum,Fintype.card_prod];omega
  let eq : P ≃ Fin 2 × Fin (2*n+1) := Fintype.equivOfCardEq (by
    rw [hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];omega)
  have hw := h_witness_reindex eq Prod.fst s evenHParam
    (even_h_witness _ (hs.comp eq.symm.optionCongr.injective))
  refine grid_of_slots hb (wideGroup id) (evMark e) ?_ (Prod.fst ∘ eq) ?_ s hs lam hl ?_
    ⟨_,hw⟩
  · intro k
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective k
    exact ⟨.inl (.inl (u,w,⟨0,hn⟩)),rfl⟩
  · intro d; exact ⟨eq.symm (d,0),by simp⟩
  · intro k
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective k
    exact slot_open _ _ _ _ _ ⟨fill w,ev_clear u w e s hs lam hl⟩

theorem second_gap_even (b : ℕ) (hb : 4≤b) (hd : 2 ∣ b) :
    GridSpan 4 b (b+4) (expected 4 b (b+4)) := by
  by_cases h : 4 ∣ b
  · exact second_gap_four b hb h
  rw [second_gap_rank b hb]
  let n := b / 4
  have he : b = 4*n+2 := by omega
  rw [he]
  exact four_plus_two n (by omega)

#print axioms ev_clear
#print axioms second_gap_even
end
end RectangularH3.OneSided.Twin
