import UniformGlobal
import Wave9Cases

namespace RectangularH3.SubmissionWave9
theorem divisibleCertificate : Cert DivisibleLong :=
  fun _ _ _ h ⟨hl,hd⟩ => Packet.Multi.long_of_either_divides h hl hd

#print axioms divisibleCertificate
end RectangularH3.SubmissionWave9
