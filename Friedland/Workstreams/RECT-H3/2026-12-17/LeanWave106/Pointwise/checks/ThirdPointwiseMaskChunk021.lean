import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch021 : List Cert := [⟨15,386,13552⟩,
  ⟨15,388,397⟩,
  ⟨15,390,22939⟩,
  ⟨15,392,26228⟩,
  ⟨15,394,11885⟩,
  ⟨15,396,20763⟩,
  ⟨15,398,9828⟩,
  ⟨15,400,30718⟩,
  ⟨15,402,4378⟩,
  ⟨15,404,8773⟩,
  ⟨15,406,30582⟩,
  ⟨15,408,859⟩,
  ⟨15,410,6857⟩,
  ⟨15,412,27310⟩,
  ⟨15,414,10937⟩,
  ⟨15,416,2443⟩,
  ⟨15,418,19300⟩,
  ⟨15,420,1637⟩,
  ⟨15,422,4379⟩,
  ⟨15,424,16996⟩,
  ⟨15,426,14199⟩,
  ⟨15,428,4370⟩,
  ⟨15,430,2285⟩,
  ⟨15,432,14198⟩,
  ⟨15,434,1075⟩,
  ⟨15,436,2189⟩,
  ⟨15,438,25910⟩,
  ⟨15,440,26341⟩,
  ⟨15,442,7644⟩,
  ⟨15,444,5460⟩,
  ⟨15,446,19311⟩,
  ⟨15,448,16210⟩]
theorem batch021_checked : batch021.all check = true := by decide
#print axioms batch021_checked
end RectangularH3.ThirdGap.Pointwise
