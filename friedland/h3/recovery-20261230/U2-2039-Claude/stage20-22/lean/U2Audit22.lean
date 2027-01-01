import U2Stage22

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 60000

/-- Keep any additional prior exclusions that refine the original scope.
    For example, a build containing Claude's later reductions may use the
    later scope as T without discarding the exclusions in that build. -/
theorem scoped22 (T : Scope) (sub : ∀ {a b c}, T a b c → P a b c) :
    secondPort1113 T ↔
      secondPort1113 (onBand (onBand T base) central21) ∧
      secondPort1113 (onBand (onBand T base) finite22) := by
  constructor
  · intro h
    exact ⟨fun st g => h st ⟨g.1.1.1,g.2⟩,fun st g => h st ⟨g.1.1.1,g.2⟩⟩
  rintro ⟨cent,fin⟩ a b c st g cap edge
  rcases reduction21 st (sub g.1) g.2 cap edge with grid|⟨hp,centre|small⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact grid
  · exact cent st ⟨⟨⟨g.1,hp⟩,centre⟩,g.2⟩ cap edge
  exact fin st ⟨⟨⟨g.1,hp⟩,reduceFinite st hp small⟩,g.2⟩ cap edge

/-- Exact handover type, expanded independently of the abbreviation S. -/
theorem target22 :
    Reduction980.secondPort1113
      (Reduction980.after1267
        (U2Sector40.trim1112 (Reduction980.tail1098
          U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094))) ↔
    secondPort1113 (onBand base central21) ∧ secondPort1113 (onBand base finite22) :=
  u2_iff22

/-- Concrete tests of the two a=7 branches and of each choice of j.
    Only the scalar side conditions are discharged by kernel reduction. -/
theorem seven205Low : GridSpan 7 205 509 1016 := by
  have st : Strict 7 205 509 := ⟨by decide,by decide,by decide,by decide⟩
  exact SmallW.Raw.SharedBB.sevenJan st (by decide) (by decide +kernel) (by decide +kernel)

theorem seven205High : GridSpan 7 205 415 953 := by
  have st : Strict 7 205 415 := ⟨by decide,by decide,by decide,by decide⟩
  exact SmallW.Raw.SharedBB.sevenUpperJan st (by decide) (.inl (by decide))
    (by decide +kernel) (by decide +kernel)

theorem marks4 : GridSpan 500 501 240787 249465 := by
  have st : Strict 500 501 240787 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridMarked (d:=36) st (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem marks3 : GridSpan 505 508 246708 255493 := by
  have st : Strict 505 508 246708 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridMarked (d:=36) st (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

#check target22
#print axioms target22
#print axioms scoped22
#print axioms seven205Low
#print axioms seven205High
#print axioms marks4
#print axioms marks3
end RectangularH3.U2Jan
