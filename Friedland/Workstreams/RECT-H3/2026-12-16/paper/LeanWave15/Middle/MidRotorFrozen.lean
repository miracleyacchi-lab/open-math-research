import MidRotorPackets
import MidRotor13P0
import MidRotor13P1
import MidRotor13P2
import MidRotor14P0
import MidRotor14P1
import MidRotor14P2
import MidRotor14P3
import MidRotor14P4
import MidRotor15P0
import MidRotor15P1
import MidRotor15P2
import MidRotor15P3
import MidRotor15P4
import MidRotor16P0
import MidRotor16P1
import MidRotor16P2
import MidRotor16P3
import MidRotor16P4
import MidRotor17P0
import MidRotor17P1
import MidRotor17P2
import MidRotor17P3
import MidRotor17P4
import MidRotor23P0
import MidRotor23P1
import MidRotor23P2
import MidRotor23P3
import MidRotor23P4
import MidRotor24P0
import MidRotor24P1
import MidRotor24P2

/-! The disjunction lists only certified shards. A zero row entry is never
accepted. PACKETS31 witnesses are ORed in; overlaps are not new cases. -/
namespace RectangularH3.Packet.Rotor

def Selected (a b c : ℕ) : Prop :=
  (a=13 ∧ 13≤b ∧ b≤40 ∧ pick (rows13_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=13 ∧ 41≤b ∧ b≤54 ∧ pick (rows13_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=13 ∧ 55≤b ∧ b≤64 ∧ pick (rows13_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=14 ∧ 14≤b ∧ b≤29 ∧ pick (rows14_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=14 ∧ 30≤b ∧ b≤40 ∧ pick (rows14_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=14 ∧ 41≤b ∧ b≤48 ∧ pick (rows14_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=14 ∧ 49≤b ∧ b≤56 ∧ pick (rows14_3 b) (c-(a+b+3)) ≠ 0) ∨
  (a=14 ∧ 57≤b ∧ b≤64 ∧ pick (rows14_4 b) (c-(a+b+3)) ≠ 0) ∨
  (a=15 ∧ 15≤b ∧ b≤29 ∧ pick (rows15_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=15 ∧ 30≤b ∧ b≤40 ∧ pick (rows15_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=15 ∧ 41≤b ∧ b≤48 ∧ pick (rows15_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=15 ∧ 49≤b ∧ b≤56 ∧ pick (rows15_3 b) (c-(a+b+3)) ≠ 0) ∨
  (a=15 ∧ 57≤b ∧ b≤64 ∧ pick (rows15_4 b) (c-(a+b+3)) ≠ 0) ∨
  (a=16 ∧ 16≤b ∧ b≤29 ∧ pick (rows16_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=16 ∧ 30≤b ∧ b≤40 ∧ pick (rows16_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=16 ∧ 41≤b ∧ b≤48 ∧ pick (rows16_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=16 ∧ 49≤b ∧ b≤56 ∧ pick (rows16_3 b) (c-(a+b+3)) ≠ 0) ∨
  (a=16 ∧ 57≤b ∧ b≤64 ∧ pick (rows16_4 b) (c-(a+b+3)) ≠ 0) ∨
  (a=17 ∧ 17≤b ∧ b≤29 ∧ pick (rows17_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=17 ∧ 30≤b ∧ b≤40 ∧ pick (rows17_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=17 ∧ 41≤b ∧ b≤48 ∧ pick (rows17_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=17 ∧ 49≤b ∧ b≤56 ∧ pick (rows17_3 b) (c-(a+b+3)) ≠ 0) ∨
  (a=17 ∧ 57≤b ∧ b≤64 ∧ pick (rows17_4 b) (c-(a+b+3)) ≠ 0) ∨
  (a=23 ∧ 23≤b ∧ b≤29 ∧ pick (rows23_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=23 ∧ 30≤b ∧ b≤40 ∧ pick (rows23_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=23 ∧ 41≤b ∧ b≤48 ∧ pick (rows23_2 b) (c-(a+b+3)) ≠ 0) ∨
  (a=23 ∧ 49≤b ∧ b≤56 ∧ pick (rows23_3 b) (c-(a+b+3)) ≠ 0) ∨
  (a=23 ∧ 57≤b ∧ b≤64 ∧ pick (rows23_4 b) (c-(a+b+3)) ≠ 0) ∨
  (a=24 ∧ 24≤b ∧ b≤40 ∧ pick (rows24_0 b) (c-(a+b+3)) ≠ 0) ∨
  (a=24 ∧ 41≤b ∧ b≤54 ∧ pick (rows24_1 b) (c-(a+b+3)) ≠ 0) ∨
  (a=24 ∧ 55≤b ∧ b≤64 ∧ pick (rows24_2 b) (c-(a+b+3)) ≠ 0)

def Frozen (a b c : ℕ) : Prop :=
  packetKeys a b c ∨ (L a b+5≤c ∧ c+6≤2*L a b ∧ Selected a b c)

set_option maxHeartbeats 900000 in
theorem grid_frozen {a b c : ℕ} (hs : Strict a b c) (h : Frozen a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h | ⟨hl,hu,h⟩
  · exact grid_packet h
  rcases h with ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩|
    ⟨rfl,hb,hb',he⟩
  · exact grid_row hs hl hu (section13_0 b hb hb') he
  · exact grid_row hs hl hu (section13_1 b hb hb') he
  · exact grid_row hs hl hu (section13_2 b hb hb') he
  · exact grid_row hs hl hu (section14_0 b hb hb') he
  · exact grid_row hs hl hu (section14_1 b hb hb') he
  · exact grid_row hs hl hu (section14_2 b hb hb') he
  · exact grid_row hs hl hu (section14_3 b hb hb') he
  · exact grid_row hs hl hu (section14_4 b hb hb') he
  · exact grid_row hs hl hu (section15_0 b hb hb') he
  · exact grid_row hs hl hu (section15_1 b hb hb') he
  · exact grid_row hs hl hu (section15_2 b hb hb') he
  · exact grid_row hs hl hu (section15_3 b hb hb') he
  · exact grid_row hs hl hu (section15_4 b hb hb') he
  · exact grid_row hs hl hu (section16_0 b hb hb') he
  · exact grid_row hs hl hu (section16_1 b hb hb') he
  · exact grid_row hs hl hu (section16_2 b hb hb') he
  · exact grid_row hs hl hu (section16_3 b hb hb') he
  · exact grid_row hs hl hu (section16_4 b hb hb') he
  · exact grid_row hs hl hu (section17_0 b hb hb') he
  · exact grid_row hs hl hu (section17_1 b hb hb') he
  · exact grid_row hs hl hu (section17_2 b hb hb') he
  · exact grid_row hs hl hu (section17_3 b hb hb') he
  · exact grid_row hs hl hu (section17_4 b hb hb') he
  · exact grid_row hs hl hu (section23_0 b hb hb') he
  · exact grid_row hs hl hu (section23_1 b hb hb') he
  · exact grid_row hs hl hu (section23_2 b hb hb') he
  · exact grid_row hs hl hu (section23_3 b hb hb') he
  · exact grid_row hs hl hu (section23_4 b hb hb') he
  · exact grid_row hs hl hu (section24_0 b hb hb') he
  · exact grid_row hs hl hu (section24_1 b hb hb') he
  · exact grid_row hs hl hu (section24_2 b hb hb') he

#print axioms grid_frozen
end RectangularH3.Packet.Rotor
