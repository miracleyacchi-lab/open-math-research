import FAV24ColoredProbeGeometryV52039
import FAV24ReceiverBlockLeadTransport2039

namespace RectangularH3.FA2039S
open RectangularH3 Matrix
noncomputable section
namespace ColoredRouting2039
variable {a b r : ℕ} {D : OwnerSystem2039 a b r} (R : ColoredRouting2039 D)

/-- Whole receiver coefficient equality through one fixed shared
physical column/readout system, not two independent chart ranks. -/
theorem receiverBlock_probe (c : ℕ) (x : Fin a)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) :
    receiverBlock2039 ((R.chart c).mat Y Z) (R.chart c).tags x =
      receiverBlock2039 (((R.probe x).physicalChart c).mat Y Z) ((R.probe x).physicalChart c).tags x := by
  change receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z
      (R.chart c).lead D.source D.basis D.src D.q0 D.qs)
      (physicalColumnOwner2039 D.owner D.next D.l R.dest) x =
    receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z
      ((R.probe x).physicalChart c).lead D.source D.basis D.src D.q0 D.qs)
      (physicalColumnOwner2039 D.owner D.next D.l (R.probe x).dest) x
  apply physicalReceiverBlockLeadTransport2039
  · exact fun p=>(R.probeDest_iff x p).symm
  · intro q p hs
    have hC:=R.chart_lead c p q hs x
    have hs' : cofactorIndexSupport2039 (R.probe x).src (R.probe x).q0 (R.probe x).qs q p := by
      change cofactorIndexSupport2039 D.src D.q0 D.qs q p
      exact hs
    have hP := (R.probe x).physicalChart_lead c p q hs' x
    change ((R.probe x).physicalChart c).lead x q p =
      if x=(R.probe x).dest p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 at hP
    rw [hC,hP]
    by_cases he:x=R.dest p
    · have hp : x=(R.probe x).dest p := ((R.probeDest_iff x p).mpr he.symm).symm
      rw [if_pos he,if_pos hp]
    · have hp : ¬ x=(R.probe x).dest p := fun eq=>he ((R.probeDest_iff x p).mp eq.symm).symm
      rw [if_neg he,if_neg hp]

theorem grid_of_probe_fills (c : ℕ)
    (fills : ∀x,∃Y:Fin r→Fin b→ℂ,∃Z:Fin r→Fin c→ℂ,
      Function.Surjective (receiverBlock2039 (((R.probe x).physicalChart c).mat Y Z)
        ((R.probe x).physicalChart c).tags x).mulVec) : GridSpan a b c r := by
  apply (R.chart c).grid_of_receiver_fills
  intro x
  obtain ⟨Y,Z,h⟩ := fills x
  refine ⟨Y,Z,?_⟩
  rw [R.receiverBlock_probe c x Y Z]
  exact h

end ColoredRouting2039
#print axioms ColoredRouting2039.receiverBlock_probe
#print axioms ColoredRouting2039.grid_of_probe_fills
end
end RectangularH3.FA2039S
