import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch007 : List Cert := [⟨11,332,717⟩,
  ⟨11,334,1299⟩,
  ⟨11,336,749⟩,
  ⟨13,87,1231⟩,
  ⟨13,89,4976⟩,
  ⟨13,153,1943⟩,
  ⟨13,155,4168⟩,
  ⟨13,157,5598⟩,
  ⟨13,159,883⟩,
  ⟨13,161,4096⟩,
  ⟨13,163,3278⟩,
  ⟨13,165,4913⟩,
  ⟨13,167,3759⟩,
  ⟨13,169,207⟩,
  ⟨13,171,4472⟩,
  ⟨13,173,2667⟩,
  ⟨13,175,139⟩,
  ⟨13,177,2458⟩,
  ⟨13,179,1461⟩,
  ⟨13,181,4129⟩,
  ⟨13,183,4446⟩,
  ⟨13,185,4465⟩,
  ⟨13,187,3583⟩,
  ⟨13,189,206⟩,
  ⟨13,191,4400⟩,
  ⟨13,193,7614⟩,
  ⟨13,195,287⟩,
  ⟨13,197,344⟩,
  ⟨13,199,7002⟩,
  ⟨13,201,275⟩,
  ⟨13,203,3278⟩,
  ⟨13,205,5300⟩]
theorem batch007_checked : batch007.all check = true := by decide
#print axioms batch007_checked
end RectangularH3.ThirdGap.Pointwise
