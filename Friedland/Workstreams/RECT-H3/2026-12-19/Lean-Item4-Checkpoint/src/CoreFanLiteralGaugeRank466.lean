import CoreFanLiteralGaugeKernel465

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section

theorem literal_left_projection_rank466 {a b c r : ℕ} (m : Mark293 a b c r)
    (hx : ∀ i, ∃ j, m.x i j≠0) (hy : ∀ i, ∃ j, m.y i j≠0)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    let L := ker (literalJac293 m).transpose.mulVecLin
    finrank ℂ (range ((literalPairProjection465 m).domRestrict L)) + 2*r=finrank ℂ L := by
  classical
  dsimp only
  let L := ker (literalJac293 m).transpose.mulVecLin
  let D := (literalPairProjection465 m).domRestrict L
  let E := (literalGauge463 m).codRestrict L
    (fun u => LinearMap.mem_ker.mpr (literalGauge_left_null463 m u))
  have hE : Function.Injective E := by
    intro u v h
    apply literalGauge_injective463 m hx hy
    exact congrArg Subtype.val h
  have hBase := literal_left_pair_projection_kernel465 m hx hy hInd hR
  have hK : ker D=range E := by
    apply Submodule.ext
    intro u
    constructor
    · intro hu
      have hm : u.val∈L ⊓ ker (literalPairProjection465 m) :=
        ⟨u.property,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hu)⟩
      rw [show L ⊓ ker (literalPairProjection465 m)=_ from hBase] at hm
      obtain ⟨w,hw⟩ := hm
      exact ⟨w,Subtype.ext hw⟩
    · rintro ⟨w,rfl⟩
      have hm : literalGauge463 m w∈range (literalGauge463 m) := ⟨w,rfl⟩
      rw [← hBase] at hm
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hm.2)
  have hz := D.finrank_range_add_finrank_ker
  rw [hK,LinearMap.finrank_range_of_inj hE,Module.finrank_pi_fintype] at hz
  simpa [D,L,Module.finrank_prod,Nat.mul_comm] using hz

#print axioms literal_left_projection_rank466
end
end RectangularH3.FortyEight.SmallWide
