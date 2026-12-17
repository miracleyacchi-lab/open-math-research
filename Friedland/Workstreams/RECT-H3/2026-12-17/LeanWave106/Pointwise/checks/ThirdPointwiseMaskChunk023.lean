import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch023 : List Cert := [⟨15,514,14199⟩,
  ⟨15,516,20754⟩,
  ⟨15,518,612⟩,
  ⟨15,520,30582⟩,
  ⟨15,522,403⟩,
  ⟨15,524,2253⟩,
  ⟨15,526,6006⟩,
  ⟨15,528,587⟩,
  ⟨15,530,6281⟩,
  ⟨15,532,25258⟩,
  ⟨15,534,20205⟩,
  ⟨15,536,13811⟩,
  ⟨15,538,18724⟩,
  ⟨15,540,20855⟩,
  ⟨15,542,13686⟩,
  ⟨15,544,18573⟩,
  ⟨15,546,22943⟩,
  ⟨15,548,26230⟩,
  ⟨15,550,2189⟩,
  ⟨15,552,6462⟩,
  ⟨15,554,26213⟩,
  ⟨15,556,137⟩,
  ⟨15,558,1334⟩,
  ⟨15,560,29381⟩,
  ⟨15,562,3294⟩,
  ⟨15,564,4372⟩,
  ⟨15,566,19343⟩,
  ⟨15,568,12098⟩,
  ⟨15,570,16393⟩,
  ⟨15,572,21387⟩,
  ⟨15,574,9956⟩,
  ⟨15,576,2185⟩]
theorem batch023_checked : batch023.all check = true := by decide
#print axioms batch023_checked
end RectangularH3.ThirdGap.Pointwise
