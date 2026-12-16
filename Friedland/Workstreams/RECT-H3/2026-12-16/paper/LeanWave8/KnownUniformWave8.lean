import Wave8Cases
import PacketStarUniform
namespace RectangularH3.SubmissionWave8
theorem uniform_verified : UniformCertificate := by
  intro a b c hs hh
  obtain ⟨m,k,e,hr,hb,hc,hk,hkm,he,hem⟩ := hh
  have ha : 3≤a := (by decide : 3≤4).trans hs.first
  exact Packet.Star.uniform_expected ha hr hb hc hk hkm he hem
#print axioms uniform_verified
end RectangularH3.SubmissionWave8
