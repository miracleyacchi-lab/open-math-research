import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch024 : List Cert := [⟨15,578,4507⟩,
  ⟨15,580,9829⟩,
  ⟨15,582,32638⟩,
  ⟨15,584,5434⟩,
  ⟨15,586,2797⟩,
  ⟨15,588,28150⟩,
  ⟨15,590,1463⟩,
  ⟨15,592,7097⟩,
  ⟨15,594,22388⟩,
  ⟨15,596,11385⟩,
  ⟨15,598,6299⟩,
  ⟨15,600,26212⟩,
  ⟨15,602,9453⟩,
  ⟨15,604,20882⟩,
  ⟨15,606,16996⟩,
  ⟨15,608,30583⟩,
  ⟨15,610,4370⟩,
  ⟨15,612,2285⟩,
  ⟨15,614,29534⟩,
  ⟨15,616,2203⟩,
  ⟨15,618,6285⟩,
  ⟨15,620,25434⟩,
  ⟨15,622,1093⟩,
  ⟨15,624,139⟩,
  ⟨15,626,21140⟩,
  ⟨15,628,21247⟩,
  ⟨15,630,12030⟩,
  ⟨15,632,16916⟩,
  ⟨15,634,22975⟩,
  ⟨15,636,10102⟩,
  ⟨15,638,2221⟩,
  ⟨16,110,61752⟩]
theorem batch024_checked : batch024.all check = true := by decide
#print axioms batch024_checked
end RectangularH3.ThirdGap.Pointwise
