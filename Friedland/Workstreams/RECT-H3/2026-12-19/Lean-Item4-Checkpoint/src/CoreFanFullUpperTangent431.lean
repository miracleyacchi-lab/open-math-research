import CoreFanActualContactStationary370

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

/-- At the original full-support saturated point every actual
admissible pair velocity has contact image in the original outer
annihilator's dual. Hence its moving radial term is killed by Z. -/
theorem full_upper_pair_tangent431 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ)
    (word : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (v : Mark293 a b c r)
    (hSat : let m := literalMarkOf294 (x ∘ inc)
            let T := slices293 (fun p => eval x (word p))
            stationaryRadials368 m ⊔ stationaryContactSum368 m T =
              stationaryRadials368 m ⊔ stationaryTangencySum368 m T)
    (hTan : let m := literalMarkOf294 (x ∘ inc)
            let T := slices293 (fun p => eval x (word p))
            ∀ i, pairMotion362 v i∈ker (literalBorderFirst365 m T i)) :
    ∀ i, literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) i *ᵥ pairMotion362 v i ∈
      extendedContact308 inc word x := by
  dsimp only at hSat hTan
  intro i
  rw [actual_contact_stationary370,hSat]
  apply Submodule.mem_sup_right
  apply (le_iSup (fun j =>
    (ker (literalBorderFirst365 (literalMarkOf294 (x ∘ inc))
      (slices293 (fun p => eval x (word p))) j)).map
      (literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) j).mulVecLin) i)
  exact Submodule.mem_map_of_mem (hTan i)

#print axioms full_upper_pair_tangent431
end
end RectangularH3.FortyEight.SmallWide
