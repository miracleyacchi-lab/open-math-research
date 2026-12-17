import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch015 : List Cert := [⟨14,177,4298⟩,
  ⟨14,178,1515⟩,
  ⟨14,179,13156⟩,
  ⟨14,180,12900⟩,
  ⟨14,181,3893⟩,
  ⟨14,182,4791⟩,
  ⟨14,183,1073⟩,
  ⟨14,184,8265⟩,
  ⟨14,185,8654⟩,
  ⟨14,186,2358⟩,
  ⟨14,187,9776⟩,
  ⟨14,188,13932⟩,
  ⟨14,189,15854⟩,
  ⟨14,190,1161⟩,
  ⟨14,191,107⟩,
  ⟨14,192,1419⟩,
  ⟨14,193,4932⟩,
  ⟨14,194,9030⟩,
  ⟨14,195,11060⟩,
  ⟨14,196,13029⟩,
  ⟨14,197,6639⟩,
  ⟨14,198,4653⟩,
  ⟨14,199,206⟩,
  ⟨14,200,3483⟩,
  ⟨14,201,8720⟩,
  ⟨14,202,12900⟩,
  ⟨14,203,14798⟩,
  ⟨14,204,15231⟩,
  ⟨14,205,1059⟩,
  ⟨14,206,1806⟩,
  ⟨14,207,3535⟩,
  ⟨14,208,326⟩]
theorem batch015_checked : batch015.all check = true := by decide
#print axioms batch015_checked
end RectangularH3.ThirdGap.Pointwise
