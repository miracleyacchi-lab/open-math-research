import MidRotorSupplement
import MidTripleGate
import MidTripleData13
import MidTripleData14
import MidTripleData15
import MidTripleData16
import MidTripleData17
import MidTripleData18
import MidTripleData19
import MidTripleData20
import MidTripleData21
import MidTripleData22
import MidTripleData23
import MidTripleData24

/-! Each packed entry is checked at its own exact rank. -/
namespace RectangularH3.Packet.Triple

def NewKeys (a b c : ℕ) : Prop :=
  InList data13 a b c ∨
  InList data14 a b c ∨
  InList data15 a b c ∨
  InList data16 a b c ∨
  InList data17 a b c ∨
  InList data18 a b c ∨
  InList data19 a b c ∨
  InList data20 a b c ∨
  InList data21 a b c ∨
  InList data22 a b c ∨
  InList data23 a b c ∨
  InList data24 a b c

theorem grid_keys {a b c : ℕ} (hs : Strict a b c) (h : NewKeys a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hh : ∃ code, probe a b c code = true := by
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h
    · exact checked_list verified13 h
    · exact checked_list verified14 h
    · exact checked_list verified15 h
    · exact checked_list verified16 h
    · exact checked_list verified17 h
    · exact checked_list verified18 h
    · exact checked_list verified19 h
    · exact checked_list verified20 h
    · exact checked_list verified21 h
    · exact checked_list verified22 h
    · exact checked_list verified23 h
    · exact checked_list verified24 h
  obtain ⟨_,ht⟩ := hh
  exact grid_probe ha (ha.trans hb) (by omega) ht

def TotalKeys (a b c : ℕ) : Prop := Rotor.FullSelection a b c ∨ NewKeys a b c

theorem grid_total {a b c : ℕ} (hs : Strict a b c) (h : TotalKeys a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h
  · exact Rotor.grid_selection hs h
  exact grid_keys hs h

#print axioms grid_keys
#print axioms grid_total
end RectangularH3.Packet.Triple
