import TriAAS001Part0
import TriAAS001Part3
import TriAAS001Part6
import TriAAS001Part9
import TriAAS001Part12
import TriAAS001Part15

namespace RectangularH3.SmallW.Raw.Cert.S001
open Layout
set_option Elab.async false
set_option maxHeartbeats 360000000
set_option maxRecDepth 120000
noncomputable section

theorem answer : Verified ⟨5,6,0,(18,37),(18,37),true,true,true⟩:=by
  apply endAA q w levels 18 (by decide +kernel)
  intro t ht
  rcases t with _|t
  · exact panel0
  rcases t with _|t
  · exact panel1
  rcases t with _|t
  · exact panel2
  rcases t with _|t
  · exact panel3
  rcases t with _|t
  · exact panel4
  rcases t with _|t
  · exact panel5
  rcases t with _|t
  · exact panel6
  rcases t with _|t
  · exact panel7
  rcases t with _|t
  · exact panel8
  rcases t with _|t
  · exact panel9
  rcases t with _|t
  · exact panel10
  rcases t with _|t
  · exact panel11
  rcases t with _|t
  · exact panel12
  rcases t with _|t
  · exact panel13
  rcases t with _|t
  · exact panel14
  rcases t with _|t
  · exact panel15
  rcases t with _|t
  · exact panel16
  rcases t with _|t
  · exact panel17
  omega
#print axioms answer
end
end RectangularH3.SmallW.Raw.Cert.S001
