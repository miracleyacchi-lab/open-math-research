import FAV24ColoredProbeGeometryV92039
import FAV24ReceiverBlockLeadTransportV22039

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
      ((R.probe x).physicalChart c).lead
      (R.probe x).source (R.probe x).basis (R.probe x).src (R.probe x).q0 (R.probe x).qs)
      (physicalColumnOwner2039 D.owner D.next D.l (R.probe x).dest) x
  have hs : (fun p:D.Transfer=>(R.probe x).source p)=D.source := by
    funext p
    rfl
  have hb : (fun p:D.Transfer=>fun i:Fin b=>(R.probe x).basis p i)=D.basis := by
    funext p i
    exact R.probeBasis x p i
  have hsrc : (fun p:D.Transfer=>fun i:Fin b=>(R.probe x).src p i)=D.src := by
    funext p i
    exact R.probeSrc x p i
  have hq0 : (fun p:D.Transfer=>(show D.Pair from (R.probe x).q0 p))=D.q0 := by
    funext p
    exact R.probeQ0 x p
  have hqs : (fun p:D.Transfer=>fun i:Fin b=>(show D.Pair from (R.probe x).qs p i))=D.qs := by
    funext p i
    exact R.probeQs x p i
  rw [hs,hb,hsrc,hq0,hqs]
  apply physicalReceiverBlockLeadTransport2039
  · exact fun p=>(R.probeDest_iff x p).symm
  · intro q p hs
    have hC:=R.chart_lead c p q hs x
    have hs' : cofactorIndexSupport2039 (R.probe x).src (R.probe x).q0 (R.probe x).qs q p :=
      R.probeSupport x p q hs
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
