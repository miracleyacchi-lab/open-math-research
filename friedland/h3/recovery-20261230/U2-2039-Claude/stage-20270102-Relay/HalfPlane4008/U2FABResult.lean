import HalfPlaneFinite112
import HalfPlaneInfinite
import FAWide

namespace RectangularH3.HalfBox
open Backwards107 Backwards107.YearEnd Reduction980
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000

theorem pair_ranks :
    smallRankHigh0225 16 17 216 = 119 ∧ smallRankHigh0225 16 18 232 = 132 ∧
    expected 16 17 119 = 216 ∧ expected 16 18 132 = 232 := by decide +kernel

theorem partition : finite1275 ↔ Box193 (other A) ∧ Box193 (other B) ∧
    Box193 (fun a b r => A a b r ∧ Pair a b r) := by
  constructor
  · intro h
    exact ⟨fun a b r e => h.1 a b r e.1,fun a b r e => h.2 a b r e.1,
      fun a b r e => h.1 a b r e.1⟩
  · rintro ⟨ha,hb,hp⟩
    refine finite1275_two.mpr ⟨?_,hb⟩
    intro a b r h
    by_cases e:Half a b r
    · exact hp a b r ⟨h.1,h.2 e⟩
    · exact ha a b r ⟨h.1,e⟩

#print axioms pair_ranks
#print axioms partition
#print axioms FBHalf
#print axioms last_pair
#print axioms finite1275_two
#print axioms EvenDivisor.halfDiv_underfilled_grid2039
#print axioms DotFiniteNarrow2039.fbHalfDivPhysical2039
#print axioms U2Jan.HalfFinite112.count
#print axioms U2Jan.HalfFinite112.proved
#print axioms U2Jan.HalfFinite112.exact_count
#print axioms U2Jan.HalfFinite112.finite_iff
#print axioms U2Jan.HalfJoint.former_example
#print axioms U2Jan.HalfJoint.short_iff
#print axioms U2Jan.HalfJoint.central_iff
#print axioms U2Jan.HalfFamily.old_upper
#print axioms U2Jan.HalfFamily.no_axis
#print axioms U2Jan.Repeat.lemma810
#print axioms U2Jan.High77.Assembly.restore
end RectangularH3.HalfBox
