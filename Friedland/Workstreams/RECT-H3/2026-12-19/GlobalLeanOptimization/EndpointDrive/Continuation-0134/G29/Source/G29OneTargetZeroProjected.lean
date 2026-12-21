import G29OneTargetZeroCoordinateWitness
import G29OneTargetZeroPackageMap
import G29OneTargetCompletedSpan

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped TensorProduct

/-- Actual seeded first receiver, using only original G29 marks. Read-back
is to the exact canonical M Completion, not to an arbitrary auxiliary
full-rank matrix. -/
theorem receiver_zero_native_projected0005 :
    ∃ t : RawYZ2320 → ℂ,
      Function.Surjective (nativeStartProjection 0) ∧
      Function.Surjective (zPlaceProjection 0) ∧
      (nativeStartProjection 0).ker = yRemoved2320 t 0 ∧
      (zPlaceProjection 0).ker = zRemoved2320 t 0 ∧
      Function.Surjective (cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342
        nativeSpeed2342 (fun _ g => g) 0 t (nativeStartProjection 0) (zPlaceProjection 0)) := by
  obtain ⟨Y,V,hGood,hStep,hr⟩ := recv0_frozen_Y_coordinate_surj
  let t := recv0RawSeed (receiverZeroBanks Y)
  let S := LinearMap.range (recv0ProjectedMap t)
  have hY := recv0_raw_quotient_y_exact0027 Y
  have hZ := recv0_raw_quotient_z_exact0027 (receiverZeroBanks Y)
  refine ⟨t,hY.1,hZ.1,hY.2,hZ.2,LinearMap.range_eq_top.mp ?_⟩
  change S=⊤
  have H : ∀ s a j, V s a j ⊗ₜ[ℂ] (Pi.single a 1 : CoordG 0 → ℂ) ∈ S := by
    intro s
    induction s using Fin.induction with
    | zero =>
      intro a z
      exact Fin.elim0 (Fin.cast (recv0_before_zero a) z)
    | succ s ih =>
      intro a j
      obtain ⟨F,N,Q,hQ,hFY,hK,_hN,hFs,hread⟩ := hStep s
      let p := Fin.cast (recv0_before_step s a).symm j
      have he : Fin.cast (recv0_before_step s a) p = j := Fin.ext rfl
      rw [←he,hread]
      refine Fin.addCases (fun u => ?_) (fun u => ?_) p
      · simpa only [Fin.append_left] using ih a u
      · simpa only [Fin.append_right] using
          receiver_zero_package_mem0005 s Y (hGood s.castSucc).1 F N Q hQ hFY hK hFs a u
  let U : CoordG 0 → Fin (K 0) → VecK 0 :=
    fun a j => V (Fin.last 23) a (Fin.cast (recv0_before_final a).symm j)
  exact placed_products_tensor_span0005 0 U hr S
    (fun a j => H (Fin.last 23) a (Fin.cast (recv0_before_final a).symm j))

#print axioms receiver_zero_native_projected0005
end RectangularH3.G29OneTarget
