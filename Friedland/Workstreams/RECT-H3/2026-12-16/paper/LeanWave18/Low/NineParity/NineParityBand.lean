import Wave17NineFinal

/-!
The remaining seeds are parity-specific. Propagating their first possible
widths rather than the global minimum gives an unbounded strip on both
parities for gap 6, and on even widths already for gaps 4 and 5.
-/
namespace RectangularH3.SubmissionWave18.Nine
open SubmissionWave15 SubmissionWave16 SubmissionWave17.NineFinal

theorem parity_dispatch {b c : ℕ} (hs : Strict 9 b c) (hc : c ≤ L 9 b)
    (need : ∀ v, v ≤ b → v%2=b%2 → (v,c-b)∈outstanding9 →
      GridSpan 9 v (v+(c-b)) (expected 9 v (v+(c-b)))) :
    GridSpan 9 b c (expected 9 b c) := by
  apply short9_noBase hs hc
  intro v hv hp hm
  by_cases h : (v,c-b)∈checked9
  · exact checked9_grid v _ h
  exact need v hv hp (List.mem_filter.mpr ⟨hm,decide_eq_true h⟩)

def FirstBand (b u : ℕ) : Prop :=
  6 ≤ u ∨ (b%2=0 ∧ (4 ≤ u ∨ (u=2 ∧ b<198) ∨ b<18)) ∨
    (b%2=1 ∧ (b<21 ∨ (u≠5 ∧ b<25) ∨ (u=1 ∧ b<51)))

private theorem ranges :
    outstanding9.all (fun j => decide
      (j.2<6 ∧ (j.1%2=0 → j.2<4 ∧ (j.2=2 → 198≤j.1) ∧ 18≤j.1) ∧
       (j.1%2=1 → 21≤j.1 ∧ (j.2≠5 → 25≤j.1) ∧ (j.2=1 → 51≤j.1)))) = true :=
  by decide +kernel

theorem short9_first_band {b c : ℕ} (hs : Strict 9 b c) (hc : c ≤ L 9 b)
    (h : FirstBand b (c-b)) : GridSpan 9 b c (expected 9 b c) := by
  apply parity_dispatch hs hc
  intro v hv hp hm
  have ht := of_decide_eq_true (List.all_eq_true.mp ranges _ hm)
  dsimp only at ht
  unfold FirstBand at h
  omega

theorem short9_six {b : ℕ} (hb : 9≤b) :
    GridSpan 9 b (b+6) (expected 9 b (b+6)) := by
  exact short9_first_band
    (ShortPlateau.short_strict_of_gap (by decide) hb (by decide) (by decide))
    (by unfold L; omega) (.inl (by omega))

theorem short9_even_four_to_seven {b c : ℕ} (hs : Strict 9 b c) (hb : b%2=0)
    (hlo : b+4 ≤ c) (hhi : c ≤ b+7) : GridSpan 9 b c (expected 9 b c) :=
  short9_first_band hs (by unfold L; omega) (.inr (.inl ⟨hb,.inl (by omega)⟩))

#print axioms short9_first_band
#print axioms short9_six
#print axioms short9_even_four_to_seven
end RectangularH3.SubmissionWave18.Nine
