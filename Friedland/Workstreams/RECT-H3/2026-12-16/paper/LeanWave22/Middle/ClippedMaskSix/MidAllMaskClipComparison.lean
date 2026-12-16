import MidAllMaskClipData19_26_79

namespace RectangularH3.Packet.AllMaskClip

def collisionSlots (i : Nat) := slots_19_26_79[i]?.getD 0

theorem raw_collision :
    AllMask.load 17 8 53 (collisionSlots 8) (collisionSlots 9) 32 false +
    AllMask.load 17 8 184 (collisionSlots 10) (collisionSlots 11) 32 true = 10 := by
  decide +kernel

theorem old_gate_rejects : AllMask.test 19 26 79 12 2 11 4404407579484989002503653076619980768953147474219564563276811047452470617265852232936149198283755738348860038322944391354883541292729532414466300091298718506555728847372001806912333636930099798181831707674022877716366909074337652885162038576581208102475586231430853845197367412066660972695461732556384076205950365597905675524031189168110019069083700 collisionSlots = false := by
  decide +kernel

#print axioms raw_collision
#print axioms old_gate_rejects
end RectangularH3.Packet.AllMaskClip
