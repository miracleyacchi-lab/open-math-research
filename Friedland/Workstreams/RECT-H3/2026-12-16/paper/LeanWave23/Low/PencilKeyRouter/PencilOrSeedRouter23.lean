import ShortDirectSeeds
import PencilWideGate

/-! A reusable conditional router for an entire short-gap parity class:
all relevant first widths are either one genuine supplied seed or
already covered by a simultaneous pencil construction. -/
namespace RectangularH3.SubmissionWave23

abbrev WidthRoute (a : ℕ) (l : List (ℕ×ℕ)) : Prop :=
  ∀ {b c}, Strict a b c → c≤L a b →
    (∀ v, v≤b → v%2=b%2 → (v,c-b)∈l →
      GridSpan a v (v+(c-b)) (expected a v (v+(c-b)))) →
    GridSpan a b c (expected a b c)

theorem pencil_or_seed_band {a i u p : ℕ} {l : List (ℕ×ℕ)}
    (ha : 4≤a) (hu : 0<u) (hg : u+2<a) (route : WidthRoute a l)
    (sel : ∀ v, (v,u)∈l → v%2=p → v=i ∨ ShortPencil.Wide.Certified a v (v+u))
    (seed : GridSpan a i (i+u) (expected a i (i+u)))
    {b : ℕ} (hb : a≤b) (hp : b%2=p) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  have hs := ShortPlateau.short_strict_of_gap ha hb hu hg
  apply route hs (by unfold L; omega)
  intro v _ hv hm
  rw [Nat.add_sub_cancel_left] at hm ⊢
  rcases sel v hm (hv.trans hp) with rfl|hc
  · exact seed
  · exact ShortPencil.Wide.certified_grid hc

#print axioms pencil_or_seed_band
end RectangularH3.SubmissionWave23
