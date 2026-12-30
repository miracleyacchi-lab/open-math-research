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
  -- Every probe read is explicitly retyped on the one actual common
  -- physical label system, before any equality transport.
  let LP : Fin a→D.Pair→D.Transfer→ℂ := fun g q p=>((R.probe x).physicalChart c).lead g q p
  let SP : D.Transfer→Fin r := fun p=>(R.probe x).source p
  let MP : D.Transfer→Fin b→Fin r := fun p i=>(R.probe x).basis p i
  let BP : D.Transfer→Fin b→Bool := fun p i=>(R.probe x).src p i
  let QP : D.Transfer→D.Pair := fun p=>(R.probe x).q0 p
  let RP : D.Transfer→Fin b→D.Pair := fun p i=>(R.probe x).qs p i
  let DP : D.Transfer→Fin a := fun p=>(R.probe x).dest p
  have hS : SP=D.source := by
    funext p
    rfl
  have hM : MP=D.basis := funext (fun p=>funext (R.probeBasis x p))
  have hB : BP=D.src := funext (fun p=>funext (R.probeSrc x p))
  have hQ : QP=D.q0 := funext (R.probeQ0 x)
  have hR : RP=D.qs := funext (fun p=>funext (R.probeQs x p))
  -- Typed congrArg transports the actual source maps one by one. There
  -- is no tactic rewrite inside the mixed probe.Pair/D.Pair target.
  have hmat :
      physicalMatrix2039 D.owner D.next D.l D.u Y Z LP SP MP BP QP RP =
      physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src D.q0 D.qs := by
    calc
      _ = physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source MP BP QP RP :=
        congrArg (fun s:D.Transfer→Fin r=>physicalMatrix2039 D.owner D.next D.l D.u Y Z LP s MP BP QP RP) hS
      _ = physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis BP QP RP :=
        congrArg (fun m:D.Transfer→Fin b→Fin r=>physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source m BP QP RP) hM
      _ = physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src QP RP :=
        congrArg (fun f:D.Transfer→Fin b→Bool=>physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis f QP RP) hB
      _ = physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src D.q0 RP :=
        congrArg (fun q0:D.Transfer→D.Pair=>physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src q0 RP) hQ
      _ = physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src D.q0 D.qs :=
        congrArg (fun qs:D.Transfer→Fin b→D.Pair=>physicalMatrix2039 D.owner D.next D.l D.u Y Z LP D.source D.basis D.src D.q0 qs) hR
  have hcommon :
      receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z
        (R.chart c).lead D.source D.basis D.src D.q0 D.qs)
        (physicalColumnOwner2039 D.owner D.next D.l R.dest) x =
      receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z
        LP D.source D.basis D.src D.q0 D.qs)
        (physicalColumnOwner2039 D.owner D.next D.l DP) x := by
    apply physicalReceiverBlockLeadTransport2039
    · exact fun p=>(R.probeDest_iff x p).symm
    · intro q p hs
      have hC:=R.chart_lead c p q hs x
      have hpSupport:=R.probeSupport x p q hs
      have hP := (R.probe x).physicalChart_lead c p q hpSupport x
      have hpRead : LP x q p =
          if x=DP p then (if D.transferMask p (D.l q) then (D.sign p:ℂ) else 0) else 0 := hP
      rw [hC,hpRead]
      by_cases he:x=R.dest p
      · have hp : x=DP p := ((R.probeDest_iff x p).mpr he.symm).symm
        rw [if_pos he,if_pos hp]
      · have hp : ¬x=DP p := fun eq=>he ((R.probeDest_iff x p).mp eq.symm).symm
        rw [if_neg he,if_neg hp]
  have hrow := congrArg (fun A:Matrix (TensorIndex a b c)
      (PhysicalColumns2039 a b c r D.Pair D.Transfer) ℂ =>
      receiverBlock2039 A (physicalColumnOwner2039 D.owner D.next D.l DP) x) hmat
  change receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z
    (R.chart c).lead D.source D.basis D.src D.q0 D.qs)
    (physicalColumnOwner2039 D.owner D.next D.l R.dest) x =
    receiverBlock2039 (physicalMatrix2039 D.owner D.next D.l D.u Y Z LP SP MP BP QP RP)
      (physicalColumnOwner2039 D.owner D.next D.l DP) x
  exact hcommon.trans hrow.symm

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
