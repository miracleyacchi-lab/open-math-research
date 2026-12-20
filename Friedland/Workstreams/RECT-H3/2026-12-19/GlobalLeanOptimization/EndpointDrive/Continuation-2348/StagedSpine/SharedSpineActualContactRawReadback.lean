import SharedSpineRawPairNormalQuotient
import SharedSpineActualContactSchubertCount

namespace RectangularH3.SharedSpine
open Module LinearMap Matrix

/-- Obtain the exact ordinary Schubert contact record from the raw normal
kernels at one genuine regular mark. All labels share the same radial
quotient and the same coordinates; no per-mark dual change is inserted. -/
theorem actual_contact_record_from_raw_same_quotient
    {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {k E p s b L w : ℕ}
    (R : Submodule K V) (rawT : Fin k → Submodule K V)
    (Coords : Dual K V →ₗ[K] (Fin E → K))
    (hCoord : Function.Bijective (Coords.domRestrict R.dualAnnihilator))
    (P : Submodule K (Dual K (V ⧸ R)))
    (hP : finrank K P = p)
    (hT : ∀ i, finrank K ((rawT i).map R.mkQ) = L)
    (hPi : ∀ i, finrank K (P ⊓ ((rawT i).map R.mkQ).dualAnnihilator : Submodule K (Dual K (V ⧸ R))) = s)
    (A : Fin k → Matrix (Fin E) (Fin s ⊕ Fin b) K)
    (hRaw : ∀ i, LinearMap.range (A i).mulVecLin = ((R ⊔ rawT i).dualAnnihilator).map Coords) :
    ∃ D : ActualNormalContactReadback K k E p s b L w, D.frame = A := by
  obtain ⟨e,_,hE⟩ := raw_pair_normal_coordinate_readback R Coords hCoord
  refine ⟨{
    X := V ⧸ R
    coord := e
    frame := A
    tangent := fun i => (rawT i).map R.mkQ
    support := P
    support_dim := hP
    tangent_dim := hT
    localSupport_dim := hPi
    physical := fun i => (hRaw i).trans (hE (rawT i))
  }, rfl⟩

#print axioms actual_contact_record_from_raw_same_quotient
end RectangularH3.SharedSpine
