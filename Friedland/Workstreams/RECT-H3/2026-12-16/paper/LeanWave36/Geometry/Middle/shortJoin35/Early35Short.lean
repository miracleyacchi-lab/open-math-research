import Zip12_89_95W29Grid

/-! Common short-roster splice. The left proposition uses the same
quantifiers and concrete lists as Early32Roster.ShortFive32. No other
large short certificate graph needs to be reimported. -/
namespace RectangularH3.Middle35.Short

def Keyed (a : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ b d, (b,d)∈l → GridSpan a b (b+d) (expected a b (b+d))

abbrev Five := Keyed 10 [(133,3),(154,1)] ∧ Keyed 12 [(89,6),(120,4),(139,2)]
abbrev Four := Keyed 10 [(133,3),(154,1)] ∧ Keyed 12 [(120,4),(139,2)]

theorem keyed_cons {a b d : ℕ} {l : List (ℕ × ℕ)} :
    Keyed a ((b,d)::l) ↔
      GridSpan a b (b+d) (expected a b (b+d)) ∧ Keyed a l := by
  constructor
  · intro h
    exact ⟨h b d (by simp),fun i j hj => h i j (List.mem_cons_of_mem _ hj)⟩
  rintro ⟨h,g⟩ i j hj
  rcases List.mem_cons.mp hj with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h
  exact g i j e

theorem five_iff_four : Five ↔ Four := by
  apply and_congr Iff.rfl
  rw [keyed_cons]
  exact and_iff_right OrbitFixed28.Five.Packed.zipped_grid_12_89_95

theorem two_atoms {a b d e f : ℕ} :
    Keyed a [(b,d),(e,f)] ↔
      GridSpan a b (b+d) (expected a b (b+d)) ∧
      GridSpan a e (e+f) (expected a e (e+f)) := by
  rw [keyed_cons,keyed_cons]
  exact and_congr Iff.rfl (and_iff_left (by intro i j h;cases h))

theorem four_atoms : Four ↔
    (GridSpan 10 133 136 (expected 10 133 136) ∧
      GridSpan 10 154 155 (expected 10 154 155)) ∧
    (GridSpan 12 120 124 (expected 12 120 124) ∧
      GridSpan 12 139 141 (expected 12 139 141)) :=
  and_congr two_atoms two_atoms

theorem splice {P : Prop} (h : P ↔ Five) : P ↔ Four := h.trans five_iff_four

theorem splice_target {L : Prop} (h : H3Exact ↔ Five ∧ L) :
    H3Exact ↔ Four ∧ L := h.trans (and_congr five_iff_four Iff.rfl)

#print axioms five_iff_four
#print axioms four_atoms
#print axioms splice_target
end RectangularH3.Middle35.Short
