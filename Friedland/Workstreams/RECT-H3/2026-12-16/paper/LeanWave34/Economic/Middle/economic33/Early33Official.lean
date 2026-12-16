import Early33Prices
import Early32Pair
import ShearResidual32

/-! Combine the bidirectional price test with the updated directed
selector, while proving that no lookup of prices or pair tests away
from the original point can add any further coverage. -/
namespace RectangularH3.Middle33
open SubmissionWave21 SubmissionWave22 SubmissionWave26 SubmissionWave32 ShortPencil

def Economic33 (a b c : ℕ) : Prop :=
  Bidirectional a b c ∨ Pair32 a b c ∨ Lift DirectedGeneral32 a b c

theorem economic_grid : Pointwise32 Economic33 := by
  intro a b c h
  rcases h with p|(w|o)|d
  · exact bidirectional_grid p
  · exact Wide.certified_grid w
  · exact Wide.odd_certified_grid o
  · exact lift_grid (W:=DirectedGeneral32)
      (fun _ _ _ z => constructed_gate_grid27 (G:=Steiner.Directed.Certified32)
        (fun _ _ _ q => Steiner.Directed.certified_grid32 q) z) a b c d

theorem economic_dominates : Dominates26 Economic33 := by
  intro a b c h
  exact .inr (.inr ⟨c,le_rfl,rfl,
    constructed_dominates27 Steiner.Directed.Certified32 a b c h⟩)

theorem normalize33 {a b c : ℕ} (hs : Strict a b c) :
    Lift (fun x y z => Bidirectional x y z ∨ Pair32 x y z ∨ DirectedGeneral32 x y z)
      a b c ↔ Economic33 a b c := by
  constructor
  · rintro ⟨t,ht,he,p|w|d⟩
    · exact .inl (lift_bidirectional.mp ⟨t,ht,he,p⟩)
    · exact .inr (.inl ((lift_pair_iff32 hs).mp ⟨t,ht,he,w⟩))
    · exact .inr (.inr ⟨t,ht,he,d⟩)
  · rintro (p|w|⟨t,ht,he,d⟩)
    · exact ⟨c,le_rfl,rfl,.inl p⟩
    · exact ⟨c,le_rfl,rfl,.inr (.inl w)⟩
    · exact ⟨t,ht,he,.inr (.inr d)⟩

theorem retain_shear33 {a b c : ℕ} (hs : Strict a b c) (h : Sheared32 a b c) :
    Economic33 a b c := by
  obtain ⟨t,ht,he,hp⟩ := h
  apply (normalize33 hs).mp
  refine ⟨t,ht,he,?_⟩
  rcases hp with (s|m|d)|w|o|d
  · exact .inr (.inr (.inl s))
  · exact .inr (.inr (.inr (.inl m)))
  · exact .inr (.inr (.inr (.inr (.inl d))))
  · exact .inr (.inl (.inl w))
  · exact .inr (.inl (.inr o))
  · exact .inr (.inr (.inr (.inr d)))

abbrev Large33 := NarrowMinimal26 Economic33 12 ∧
  NearMinimal26 Economic33 ∧ LongMinimal26 Economic33

theorem official_economic33 : H3Exact ↔ (SmallRefined21 ∧ Large33) :=
  with_minimal26 economic_grid economic_dominates official_target_iff_combined22

theorem with_short_economic33 {S : Prop} (e : SmallRefined21 ↔ S) :
    H3Exact ↔ (S ∧ Large33) := official_economic33.trans (and_congr e Iff.rfl)

#print axioms normalize33
#print axioms retain_shear33
#print axioms official_economic33
end RectangularH3.Middle33
