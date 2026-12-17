import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch010 : List Cert := [⟨13,335,6250⟩,
  ⟨13,337,889⟩,
  ⟨13,339,561⟩,
  ⟨13,341,5326⟩,
  ⟨13,343,817⟩,
  ⟨13,345,3311⟩,
  ⟨13,347,207⟩,
  ⟨13,349,4464⟩,
  ⟨13,351,7918⟩,
  ⟨13,353,647⟩,
  ⟨13,355,1428⟩,
  ⟨13,357,6842⟩,
  ⟨13,359,549⟩,
  ⟨13,361,3278⟩,
  ⟨13,363,4952⟩,
  ⟨13,365,3311⟩,
  ⟨13,367,206⟩,
  ⟨13,369,4369⟩,
  ⟨13,371,7646⟩,
  ⟨13,373,559⟩,
  ⟨13,375,337⟩,
  ⟨13,377,7374⟩,
  ⟨13,379,547⟩,
  ⟨13,381,3311⟩,
  ⟨13,383,6314⟩,
  ⟨13,385,2219⟩,
  ⟨13,387,1679⟩,
  ⟨13,389,4680⟩,
  ⟨13,391,7646⟩,
  ⟨13,393,887⟩,
  ⟨13,395,4112⟩,
  ⟨13,397,3294⟩]
theorem batch010_checked : batch010.all check = true := by decide
#print axioms batch010_checked
end RectangularH3.ThirdGap.Pointwise
