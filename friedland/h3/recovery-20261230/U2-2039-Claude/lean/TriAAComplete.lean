import TriAAStar
open RectangularH3 RectangularH3.Reduction980
namespace RectangularH3.SmallW.Raw
open Layout
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 90000

/-- Both k=6 rows in §7.54, one from (45) and the other from (46). -/
theorem bothSixAA : Family 5 6:=by
  intro q mem five six
  by_cases left:q∈queries plain
  · exact verified56 _ left
  apply verifiedStarAA
  by_contra right
  have nil : (tests p1).filter (fun t=>decide
      (t.a=5 ∧ t.k=6 ∧ t∉queries plain ∧ t∉queries starSpec))=[]:=by decide +kernel
  have trapped:q∈(tests p1).filter (fun t=>decide
      (t.a=5 ∧ t.k=6 ∧ t∉queries plain ∧ t∉queries starSpec)):=
    List.mem_filter.mpr ⟨mem,decide_eq_true ⟨five,six,left,right⟩⟩
  rw [nil] at trapped
  exact List.not_mem_nil trapped

#print axioms bothSixAA
end RectangularH3.SmallW.Raw
