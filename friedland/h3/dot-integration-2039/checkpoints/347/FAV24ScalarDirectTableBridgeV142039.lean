import FAV24ScalarDirectTableV22039
import FAV24ScalarPacketTableBridgeV142039
import FAV24DirectSeatPlanV142039

open scoped BigOperators
namespace RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable
noncomputable section

/-- One actual original direct-seat row theorem. All scalar table
checks are separately executable and no geometric witness is encoded. -/
theorem grid_of_direct_row (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (ok : Row.valid T F) : GridSpan F.a F.b F.c F.r := by
  obtain ⟨_,_,_,owner,h⟩ := ok
  let D := Row.raw T F
  let P := D.toRaw.toPlan (D.toRawOwner owner)
  apply P.grid_of_direct_owner_plan F.c
  intro g
  obtain ⟨fixed,sizes,fit,weight,seat,inj,cap,enough⟩ := h g
  have hprev : P.prev g=prev g := D.toRawPrev owner g
  have he : P.ell F.c g=D.ell F.c g := by
    unfold RawOwnerPlan2039.ell OwnerData.ell
    rw [hprev]
    rfl
  let assign (h:P.Active g) : Fin (P.groupSize h.val)↪Fin (P.ell F.c g) :=
    ⟨fun u=>⟨Row.seatNat T F g h.val u,by rw [he];exact seat h u⟩,
      fun u v e=>inj h u v (congrArg Fin.val e)⟩
  refine {
    fixedBound:=by rw [hprev];exact fixed
    sizes:=sizes
    fit:=by intro h;rw [he];exact fit h
    maxArm:=F.maxArm[g.val]!
    weightCap:=weight
    assign:=assign
    cap:=?_
    enough:=?_
  }
  · intro s
    let t : Fin (D.ell F.c g) := Fin.cast he s
    have eq : (∑h:P.Active g,∑u:Fin (P.groupSize h.val),
        if assign h u=s then 1+P.rawArms g h.val u else 0)=
        ∑h:D.Active g,∑u:Fin (D.groupSize h.val),
          if Row.seatNat T F g h.val u=t.val then 1+D.arms g h.val u else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro u _
      have hs : assign h u=s ↔ Row.seatNat T F g h.val u=t.val :=
        ⟨fun e=>congrArg Fin.val e,fun e=>Fin.ext e⟩
      rw [if_congr hs rfl rfl]
      rfl
    rw [eq]
    exact cap t
  · rw [hprev,he]
    exact enough

#print axioms grid_of_direct_row
end
end RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable
