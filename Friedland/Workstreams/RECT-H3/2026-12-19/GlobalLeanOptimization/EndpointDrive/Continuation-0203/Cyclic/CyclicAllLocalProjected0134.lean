import CyclicAllLocalPackageMap0134
import G29OneTargetCompletedSpan
import CyclicRosterFromLocal0027

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped TensorProduct

variable {g : Fin 25}

/-- Actual seeded first receiver, using only original G29 marks. Read-back
is to the exact canonical M Completion, not to an arbitrary auxiliary
full-rank matrix. -/
theorem receiver_native_projected0134 (data : ActualReceiverData0134 g) :
    ∃ t : RawYZ2320 → ℂ,
      Function.Surjective (nativeStartProjection g) ∧
      Function.Surjective (zPlaceProjection g) ∧
      (nativeStartProjection g).ker = yRemoved2320 t g ∧
      (zPlaceProjection g).ker = zRemoved2320 t g ∧
      Function.Surjective (cyclicProjectedCompletion0005 nativeGroup2342 nativeCenter2342
        nativeSpeed2342 (fun _ k => k) g t (nativeStartProjection g) (zPlaceProjection g)) := by
  obtain ⟨Y,V,hGood,hStep,hr⟩ := native_receiver_final_coordinate2342 g (recvBefore0134 data) (recvAdd0134 data)
    (recv_before_zero0134 data) (recv_before_cap0134 data) (recv_before_step0134 data)
    (recv_before_final0134 data) (recvNativePackage0134 data) (recvNativePackage_valid0134 data)
  let t := recvRawSeed0134 data (receiverBanks0134 g Y)
  let S := LinearMap.range (recvProjectedMap0134 g t)
  have hY := recv_raw_quotient_y_exact0134 data Y
  have hZ := recv_raw_quotient_z_exact0134 data (receiverBanks0134 g Y)
  refine ⟨t,hY.1,hZ.1,hY.2,hZ.2,LinearMap.range_eq_top.mp ?_⟩
  change S=⊤
  have H : ∀ s a j, V s a j ⊗ₜ[ℂ] (Pi.single a 1 : CoordG g → ℂ) ∈ S := by
    intro s
    induction s using Fin.induction with
    | zero =>
      intro a z
      exact Fin.elim0 (Fin.cast (recv_before_zero0134 data a) z)
    | succ s ih =>
      intro a j
      obtain ⟨F,N,Q,hQ,hFY,hK,_hN,hFs,hread⟩ := hStep s
      let p := Fin.cast (recv_before_step0134 data s a).symm j
      have he : Fin.cast (recv_before_step0134 data s a) p = j := Fin.ext rfl
      rw [←he,hread]
      refine Fin.addCases (fun u => ?_) (fun u => ?_) p
      · simpa only [Fin.append_left] using ih a u
      · simpa only [Fin.append_right] using
          receiver_package_mem0134 data s Y (hGood s.castSucc).1 F N Q hQ hFY hK hFs a u
  let U : CoordG g → Fin (K g.val) → VecK g :=
    fun a j => V (Fin.last 23) a (Fin.cast (recv_before_final0134 data a).symm j)
  exact placed_products_tensor_span0005 g U hr S
    (fun a j => H (Fin.last 23) a (Fin.cast (recv_before_final0134 data a).symm j))

/-- Only initial actual per-receiver table receipts remain. This
uses the frozen consumer, including the common raw point and actual M. -/
theorem grid_of_literal_receiver_data0134 (all : ∀ g : Fin 25, ActualReceiverData0134 g) :
    GridSpan 25 47 75 608 := by
  apply grid_of_native_receiver_witnesses0027
  intro q
  obtain ⟨t,hP,hQ,hY,hZ,honto⟩ := receiver_native_projected0134 (all q)
  exact ⟨t, nativeStartProjection q, zPlaceProjection q, hP,hQ,hY,hZ,honto⟩

#print axioms grid_of_literal_receiver_data0134
#print axioms receiver_native_projected0134
end RectangularH3.G29OneTarget
