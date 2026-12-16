import Wave16EightAfterFive
import FirstAxis9Odd
import FirstAxis10Filtered
import FirstAxis11Filtered
import FirstAxis12Filtered
import ShortSevenWithMatching

namespace RectangularH3.SubmissionWave16
open SubmissionWave14 SubmissionWave15

abbrev SeedList (a : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ b u, (b,u)∈l → GridSpan a b (b+u) (expected a b (b+u))

theorem of_list_spec {a : ℕ} {l : List (ℕ × ℕ)}
    (good : ∀ j∈l, Strict a j.1 (j.1+j.2))
    (h : H3Exact) : SeedList a l := by
  intro b u hm
  exact exact_iff_grid.mp h a b (b+u) (good (b,u) hm)

private theorem strict_from_gap {a : ℕ} {l : List (ℕ × ℕ)}
    (ha : 4≤a)
    (h : l.all (fun j => decide (a≤j.1 ∧ 0<j.2 ∧ j.2+2<a))=true) :
    ∀ j∈l, Strict a j.1 (j.1+j.2) := by
  intro j hj
  obtain ⟨hb,hu,hg⟩ := of_decide_eq_true (List.all_eq_true.mp h j hj)
  exact ShortPlateau.short_strict_of_gap ha hb hu hg

structure SmallShort : Prop where
  s39 : ShortSeed39
  s70 : ShortSeed70
  s8 : ShortEightAfterFive
  s9 : SeedList 9 (residual9.drop 4)
  s10 : SeedList 10 residual10
  s11 : SeedList 11 residual11
  s12 : SeedList 12 residual12

theorem small_of_exact (h : H3Exact) : SmallShort := by
  have H := exact_iff_grid.mp h
  refine ⟨H _ _ _ ⟨by decide,by decide,by decide,by decide⟩,
    H _ _ _ ⟨by decide,by decide,by decide,by decide⟩,?_,?_,?_,?_,?_⟩
  · exact of_list_spec (strict_from_gap (by decide) (by decide +kernel)) h
  · exact of_list_spec (strict_from_gap (by decide) (by decide +kernel)) h
  · exact of_list_spec (strict_from_gap (by decide) (by decide +kernel)) h
  · exact of_list_spec (strict_from_gap (by decide) (by decide +kernel)) h
  · exact of_list_spec (strict_from_gap (by decide) (by decide +kernel)) h

theorem short_of_bands (h : SmallShort) {a b c : ℕ} (ha : a≤12)
    (hs : Strict a b c) (hc : c≤L a b) : GridSpan a b c (expected a b c) := by
  by_cases h8 : a≤7
  · exact G59.short_first_le_seven_of_two_perfect_seeds h.s39 h.s70 hs h8 hc
  rcases (show a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact short8_from_four h.s8 hs hc
  · exact short9_noBase hs hc (fun b _ _ hm => h.s9 b _ hm)
  · exact short10_filtered hs hc (fun b _ _ hm => h.s10 b _ hm)
  · exact short11_filtered hs hc (fun b _ _ hm => h.s11 b _ hm)
  · exact short12_filtered hs hc (fun b _ _ hm => h.s12 b _ hm)

theorem seeds_of_short {n : ℕ}
    (H : ∀ a b c, Strict a b c → c≤L a b → GridSpan a b c (expected a b c)) :
    SubmissionWave10.ShortSeedsAbove n := by
  intro a u _ ha hu hg e t he _ hs
  dsimp only
  intro _
  let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
    (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
  have hb : a≤e+2*j := by omega
  exact G59.complex_of_grid (H a (e+2*j) (e+2*j+u)
    (ShortPlateau.short_strict_of_gap ha hb hu hg) (by unfold L; omega))

#print axioms small_of_exact
#print axioms short_of_bands
#print axioms seeds_of_short
end RectangularH3.SubmissionWave16
