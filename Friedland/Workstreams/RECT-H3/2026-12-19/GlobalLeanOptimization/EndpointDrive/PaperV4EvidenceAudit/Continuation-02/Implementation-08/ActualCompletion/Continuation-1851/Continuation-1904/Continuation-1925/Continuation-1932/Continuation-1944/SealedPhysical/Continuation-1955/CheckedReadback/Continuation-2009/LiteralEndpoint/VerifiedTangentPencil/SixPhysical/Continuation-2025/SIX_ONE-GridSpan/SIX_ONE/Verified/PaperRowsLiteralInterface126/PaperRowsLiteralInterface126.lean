import Plateau
/-! Definitions only, byte-for-byte proof-facing declarations from pinned
OfficialCore107, ThirdGapGridReduced105, ThirdGapRoute107, MiddleAndRoutes107,
and PaperOrder126. No geometric routing proof is recreated in this interface. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat
def ThirdFourFixture105 (a b : Nat) : Prop :=
  (a=10 ∧ b=10) ∨ (a=11 ∧ b=16) ∨
  (a=12 ∧ b=12) ∨ (a=12 ∧ b=14)

def ThirdTail107 (a b : Nat) : Prop :=
  (¬a ∣ expected a b (a+b+1)) ∧
  ((∃ s, 6≤s ∧ s<a ∧
    s*(a+b-2-s+1)≤a*b-expected a b (a+b+1) ∧
    a*b-expected a b (a+b+1)<(s+1)*(a+b-2-s) ∧
    a*b-expected a b (a+b+1)≤s*(a+b-2) ∧
    2*s+1≤a ∧ a+1≤4*s ∧ (a-2*s)*b+2≤s*(2*a-1) ∧ b+2≤4*s*s+s) ∨
  (¬ThirdFourFixture105 a b ∧
    (5≤a → 17≤b → expected a b (a+b+1)≠(a*(2*b+3)) ⌈/⌉ 4) ∧
    ((9≤a ∧ a<25 ∧ 2*b≤(3*a-1)*(2*a-1)) ∨
    (25≤a ∧ a<116 ∧ b<696))))

end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat
abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c
structure Need (P : Scope) (a b c : Nat) : Prop where
  strict : Strict a b c
  active : P a b c
  cap : Cap P a b c
  third : c = a+b+1 → ThirdTail107 a b

/-- Common guards imposed before any of the width geometries. -/
structure Late (P : Scope) (a b c : Nat) : Prop extends Need P a b c where
  row : 13 ≤ a
  gap : L a b + 5 ≤ c
  cost : 3*b < deficit a b c

structure PaperRows (P : Scope) : Prop where
  early : ∀ {a b c}, Need P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

end RectangularH3.Backwards107
