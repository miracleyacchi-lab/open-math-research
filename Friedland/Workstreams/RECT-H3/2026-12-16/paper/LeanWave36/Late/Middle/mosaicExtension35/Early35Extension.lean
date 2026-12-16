import Early34Ends

/-! A substitution principle avoids re-importing every large branch
when a new pointwise geometric filter is added. It works for a
previous filter G even without a pointwise soundness premise on G:
the only new excluded points are proved here. -/
namespace RectangularH3.Middle35
open Middle33 Middle34 SubmissionWave32 Boundary.Matching

abbrev Region := ℕ → ℕ → ℕ → Prop
variable {a b c R : ℕ}

def Face (a b c R : ℕ) := Tariff a b c R ∨ Mosaic a b c R

theorem Face.grid (h : Face a b c R) : GridSpan a b c R :=
  h.elim tariff_grid Mosaic.grid

def Combined (a b c R : ℕ) : Prop :=
  Face a b c R ∨ Face b a c R ∨ Face a c b R ∨
  Face b c a R ∨ Face c a b R ∨ Face c b a R

theorem Combined.grid (h : Combined a b c R) : GridSpan a b c R := by
  rcases h with h|h|h|h|h|h
  · exact h.grid
  · exact swap_first h.grid
  · exact swap_last h.grid
  · exact swap_first (swap_last h.grid)
  · exact swap_last (swap_first h.grid)
  · exact swap_last (swap_first (swap_last h.grid))

def Bonus (a b c : ℕ) : Prop :=
  let r := expected a b c
  Combined a b c r ∨ (Strict a b c ∧ Height a b c r)

theorem bonus_grid (a b c : ℕ) (h : Bonus a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|⟨hs,hh⟩
  · exact h.grid
  exact Height.grid hs hh

def Extend (G : Region) (a b c : ℕ) := G a b c ∨ Lift Bonus a b c

theorem extend_grid {G : Region}
    (hG : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (a b c : ℕ) (h : Extend G a b c) : GridSpan a b c (expected a b c) :=
  h.elim (hG a b c) (lift_grid bonus_grid a b c)

theorem extend_interval (G : Region) (hs : Strict a b c) :
    Extend G a b c ↔
      G a b c ∨ ∃ t, c≤t ∧ t≤expected a b c*L a b/deficit a b c ∧ Bonus a b t :=
  or_congr Iff.rfl (lift_iff_interval hs Bonus)

def Exit (G : Region) (a b c : ℕ) : Prop :=
  ¬G a b c → GridSpan a b c (expected a b c)

theorem exit_iff (G : Region) (a b c : ℕ) :
    Exit G a b c ↔ Exit (Extend G) a b c := by
  constructor
  · exact fun h hn => h (fun g => hn (.inl g))
  intro h hn
  by_cases hc : Lift Bonus a b c
  · exact lift_grid bonus_grid a b c hc
  exact h (fun w => w.elim hn hc)

theorem exit_eq (G : Region) : Exit G = Exit (Extend G) := by
  funext a b c
  exact propext (exit_iff G a b c)

theorem splice (G : Region) (F : Region → Prop) :
    (H3Exact ↔ F (Exit G)) ↔ (H3Exact ↔ F (Exit (Extend G))) := by
  rw [←exit_eq G]

/-- Concrete endpoint using neither a pure denominator nor a price,
with all four predecessors projected back to their own grid bound. -/
theorem critical_mosaic_13 {c : ℕ} (lo : 107≤c) (hi : c≤111) :
    GridSpan 13 13 c (expected 13 13 c) := by
  have he : expected 13 13 c=expected 13 13 111 := by
    rcases (show c=107 ∨ c=108 ∨ c=109 ∨ c=110 ∨ c=111 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h : Lift Bonus 13 13 c := ⟨111,hi,he,.inl (.inl (.inr menu_demo.2.2.1))⟩
  exact lift_grid bonus_grid 13 13 c h

#print axioms Combined.grid
#print axioms exit_eq
#print axioms splice
#print axioms critical_mosaic_13
end RectangularH3.Middle35
