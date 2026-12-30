import FinitePostDPExecutableArithmetic2039

/-! SOURCE-ONLY exact small scalar subbranches of original Checked family.
    The original existential bank masks and unrelated old predicates are
    not approximated or reconstructed. Positive tests only. -/
namespace RectangularH3.DotFiniteCoverage2039.FormerCheckedNumeric

def spreadFits (a b c r e : Nat) : Prop :=
  let l:=LNumeric2039 a b
  let q:=e/l
  let p:=min (q-1) (a-(2*q+4))
  a*b-r≤e ∧ c*e≤r*l ∧ (l%2=1 ∨ e%2=0) ∧ 1≤p ∧
  6*q+2*l≤p*(p-1)

instance (a b c r e : Nat) : Decidable (spreadFits a b c r e) := by
  unfold spreadFits
  dsimp only
  infer_instance

def losses (l E n c h : Nat) : Nat :=
  if E≤l*n then 0 else if (E-l*n)%2=0 then (l%2)*h else c-(l%2)*h

def adapt (a b c r : Nat) : Prop :=
  let l:=LNumeric2039 a b
  let E:=a*b-r
  let n:=r/c
  let p:=min n (a-2*(n+1))
  3≤c ∧ 2≤a ∧ a≤b ∧ 1≤n ∧ 2*(n+1)≤a ∧
  l+2*n≤p*(p-1)+1 ∧ c*E+losses l E n c (r%c)≤r*l

instance (a b c r : Nat) : Decidable (adapt a b c r) := by
  unfold adapt
  dsimp only
  infer_instance

def middleTwo (a b c r : Nat) : Prop :=
  25≤a ∧ 2*a≤b ∧ b<4*a ∧ 100≤b ∧ LNumeric2039 a b+14≤c ∧
  (3*a≤b ∨ LNumeric2039 a b+20≤c) ∧
  2*(r/a)-b<14 ∧ c-LNumeric2039 a b≤2*(r/a)-b+32

instance (a b c r : Nat) : Decidable (middleTwo a b c r) := by
  unfold middleTwo
  infer_instance

/-- Checked59Root.extra already requires c = rankHigh at expected;
    actual window proof supplies precisely that equality in the bridge. -/
def extra59 (a b r : Nat) : Prop :=
  (a=23 ∧ b=64 ∧ 912≤r ∧ r≤942) ∨
  (a=47 ∧ b=187 ∧ 5470≤r ∧ r≤5603) ∨
  (a=47 ∧ b=186 ∧ 5444≤r ∧ r≤5572)

instance (a b r : Nat) : Decidable (extra59 a b r) := by
  unfold extra59
  infer_instance

def hit2039 (x : RankRow2039) : Bool :=
  let a:=x.a
  let b:=x.b
  let r:=x.r
  let c:=rankHighNumeric2039 a b r
  let E:=a*b-r
  decide (spreadFits a b c r E ∨ spreadFits a b c r (E+1)) ||
    (decide (adapt a b c r ∨ adapt a c b r ∨ adapt b c a r) ||
      (decide (middleTwo a b c r) || decide (extra59 a b r)))

end RectangularH3.DotFiniteCoverage2039.FormerCheckedNumeric
