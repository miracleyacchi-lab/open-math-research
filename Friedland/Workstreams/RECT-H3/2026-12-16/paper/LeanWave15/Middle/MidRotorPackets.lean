import MidRotorGate

/-! Strict subset of the pinned PACKETS31 keys; each is reconstructed
from genuine rotated two-donor packets, not an assumption about the JSON. -/
namespace RectangularH3.Packet.Rotor

def packetKeys (a b c : ℕ) : Prop :=
  (a=13 ∧ b=13 ∧ c=29) ∨
  (a=13 ∧ b=13 ∧ c=31) ∨
  (a=13 ∧ b=13 ∧ c=39) ∨
  (a=13 ∧ b=14 ∧ c=34) ∨
  (a=13 ∧ b=14 ∧ c=43) ∨
  (a=13 ∧ b=16 ∧ c=36) ∨
  (a=13 ∧ b=20 ∧ c=47) ∨
  (a=14 ∧ b=14 ∧ c=35) ∨
  (a=14 ∧ b=15 ∧ c=42) ∨
  (a=14 ∧ b=16 ∧ c=45) ∨
  (a=15 ∧ b=16 ∧ c=47) ∨
  (a=15 ∧ b=18 ∧ c=49) ∨
  (a=16 ∧ b=19 ∧ c=57) ∨
  (a=17 ∧ b=18 ∧ c=53) ∨
  (a=18 ∧ b=19 ∧ c=59) ∨
  (a=19 ∧ b=19 ∧ c=50)

def remainingPacketKeys (a b c : ℕ) : Prop :=
  (a=13 ∧ b=13 ∧ c=30) ∨
  (a=13 ∧ b=15 ∧ c=35) ∨
  (a=14 ∧ b=14 ∧ c=45) ∨
  (a=14 ∧ b=16 ∧ c=38) ∨
  (a=15 ∧ b=16 ∧ c=49) ∨
  (a=15 ∧ b=19 ∧ c=54) ∨
  (a=16 ∧ b=18 ∧ c=51) ∨
  (a=17 ∧ b=17 ∧ c=37) ∨
  (a=17 ∧ b=17 ∧ c=38) ∨
  (a=17 ∧ b=17 ∧ c=57) ∨
  (a=18 ∧ b=18 ∧ c=43) ∨
  (a=18 ∧ b=25 ∧ c=46) ∨
  (a=20 ∧ b=21 ∧ c=44) ∨
  (a=20 ∧ b=21 ∧ c=64) ∨
  (a=21 ∧ b=21 ∧ c=46)

theorem grid_packet {a b c : ℕ} (h : packetKeys a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact grid_probe (code := 2268987180050027664080343275065130020783470018076802)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 2268256251566025196638381654492296900000591582355586)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 23392591077768439369102888501053364663184675915138)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 9293747925803248642500022159367835113037682907472224387)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 47902183374148615097739859421793994236762140136464515)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 3777074226726972123981374329503512907839352362067204)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 24486131181715558644309765599958237520446935318658)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 98809205686361678040616040206919383161535238593626242)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 15468639471291785973456464539589460087427127673699246466)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 18537394478998476249440320973640957608014035411796516994)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 1607330506812292927555111933265165933114829863229962478715523)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 784781412860712058324595444342271484308381593287906058370)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 1607330559193613711691006010966171631305222298653337484566914)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 5231283088152679880881345327690187814557686427300329412583236468498563)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 21312646639093538180856881185755606453469470913731320730674841658891772421)
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact grid_probe (code := 21372160731129937293930425928862712909739487423829309238134682833044676994)
      (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms grid_packet
end RectangularH3.Packet.Rotor
