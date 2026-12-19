import CoreFanLiteralGaugeRank466

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section

theorem literal_radial_coordinates470 {a b c r : ℕ} (m : Mark293 a b c r)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m))) :
    (∀ i, ∃ j, m.x i j ≠ 0) ∧ (∀ i, ∃ j, m.y i j ≠ 0) := by
  constructor
  · intro i
    by_contra hn
    push Not at hn
    apply hInd.ne_zero i
    funext p
    rw [literalRadial302,literalMarkOf_pack294,hn,zero_mul]
    rfl
  · intro i
    by_contra hn
    push Not at hn
    apply hInd.ne_zero i
    funext p
    rw [literalRadial302,literalMarkOf_pack294,hn,mul_zero]
    rfl

theorem literal_left_projection_excess470 {a b c r : ℕ} (m : Mark293 a b c r)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    let L := ker (literalJac293 m).transpose.mulVecLin
    finrank ℂ (range ((literalPairProjection465 m).domRestrict L)) +
      2*r + (literalJac293 m).rank = r*(a+b+c) := by
  dsimp only
  obtain ⟨hx,hy⟩ := literal_radial_coordinates470 m hInd
  rw [literal_left_projection_rank466 m hx hy hInd hR]
  have h := (literalJac293 m).transpose.mulVecLin.finrank_range_add_finrank_ker
  change (literalJac293 m).transpose.rank +
    finrank ℂ (ker (literalJac293 m).transpose.mulVecLin) =
      finrank ℂ (Arm293 a b c r → ℂ) at h
  rw [Matrix.rank_transpose,Module.finrank_pi] at h
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

#print axioms literal_radial_coordinates470
#print axioms literal_left_projection_excess470
end
end RectangularH3.FortyEight.SmallWide
