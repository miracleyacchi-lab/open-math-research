import U2Stage30
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980
namespace RectangularH3.U2Jan
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 55000

/-- d=36, E=1036, m=28, E-md=28. -/
theorem checkGrid30_1 : GridSpan 501 501 241278 249965 := by
  have st : Strict 501 501 241278 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridExceptSix30 (d:=36) st (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by unfold six30; decide +kernel)
#print axioms checkGrid30_1

/-- d=33, E=1022, m=30, E-md=32. -/
theorem checkGrid30_2 : GridSpan 490 501 236574 244468 := by
  have st : Strict 490 501 236574 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridExceptSix30 (d:=33) st (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by unfold six30; decide +kernel)
#print axioms checkGrid30_2

/-- d=33, E=993, m=30, E-md=3. -/
theorem checkGrid30_3 : GridSpan 461 501 222325 229968 := by
  have st : Strict 461 501 222325 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridExceptSix30 (d:=33) st (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by unfold six30; decide +kernel)
#print axioms checkGrid30_3

/-- d=33, E=1033, m=31, E-md=10. -/
theorem checkGrid30_4 : GridSpan 501 501 241982 249968 := by
  have st : Strict 501 501 241982 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridExceptSix30 (d:=33) st (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by unfold six30; decide +kernel)
#print axioms checkGrid30_4

/-- d=32, E=1021, m=31, E-md=29. -/
theorem checkGrid30_5 : GridSpan 490 501 236806 244469 := by
  have st : Strict 490 501 236806 := ⟨by decide,by decide,by decide,by decide⟩
  exact gridExceptSix30 (d:=32) st (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by unfold six30; decide +kernel)
#print axioms checkGrid30_5

#check target30
#print axioms target30
end RectangularH3.U2Jan
