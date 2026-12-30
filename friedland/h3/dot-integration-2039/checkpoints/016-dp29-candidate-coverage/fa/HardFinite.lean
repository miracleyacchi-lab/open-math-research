import ActualHardThreePhysical
open RectangularH3 RectangularH3.Backwards107
namespace RectangularH3.Backwards107.CurrentP71
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- Exact finite reduction of the original existential odd pencil gate.
The bounds are literal clauses of OddGate2320, not new restrictions. -/
def oddFinite (a b c r : ℕ) : Prop :=
  a ≤ b ∧ c % 2 = 1 ∧ ∃ t u : Fin (a+1),
    3 ≤ t.val ∧ t.val % 2 = 1 ∧ t.val ≤ a ∧
    c/2*t.val+u.val ≤ r ∧ 2*(a*b) ≤ 2*r+t.val*L a b ∧
    u.val ≤ a ∧ (a-u.val)*(b-u.val) ≤ r-u.val

instance (a b c r : ℕ) : Decidable (oddFinite a b c r) := by
  unfold oddFinite
  infer_instance

theorem oddFinite_iff (a b c r : ℕ) :
    oddFinite a b c r ↔ ShortPencil.Wide.OddGate2320 a b c r := by
  unfold oddFinite ShortPencil.Wide.OddGate2320
  constructor
  · rintro ⟨ab,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩
    exact ⟨ab,odd,t.val,u.val,ht,htodd,ta,room,pay,ua,mat⟩
  · rintro ⟨ab,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩
    exact ⟨ab,odd,⟨t,by omega⟩,⟨u,by omega⟩,ht,htodd,ta,room,pay,ua,mat⟩

/-- The literal mixed-three pencil bound is 2*u≤a; hence u≤a. -/
def mixedFinite (a b c r : ℕ) : Prop :=
  a ≤ b ∧ 3 ≤ c ∧ c % 2 = 1 ∧ ∃ t u : Fin (a+1),
    3 ≤ t.val ∧ t.val % 2 = 1 ∧ t.val ≤ a ∧
    (c-3)/2*t.val+3*u.val ≤ r ∧ 2*(a*b) ≤ 2*r+t.val*L a b ∧
    2*u.val ≤ a ∧ a*b ≤ r+u.val*L a b

instance (a b c r : ℕ) : Decidable (mixedFinite a b c r) := by
  unfold mixedFinite
  infer_instance

theorem mixedFinite_iff (a b c r : ℕ) :
    mixedFinite a b c r ↔ ShortPencil.Wide.MixedThreeGate2342 a b c r := by
  unfold mixedFinite ShortPencil.Wide.MixedThreeGate2342
  constructor
  · rintro ⟨ab,hc,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩
    exact ⟨ab,hc,odd,t.val,u.val,ht,htodd,ta,room,pay,ua,mat⟩
  · rintro ⟨ab,hc,odd,t,u,ht,htodd,ta,room,pay,ua,mat⟩
    exact ⟨ab,hc,odd,⟨t,by omega⟩,⟨u,by omega⟩,ht,htodd,ta,room,pay,ua,mat⟩

def pencilFinite (a b c r : ℕ) : Prop :=
  ShortPencil.Wide.Gate a b c r ∨ oddFinite a b c r ∨ mixedFinite a b c r

instance (a b c r : ℕ) : Decidable (pencilFinite a b c r) := by
  unfold pencilFinite
  infer_instance

theorem pencilFinite_iff (a b c r : ℕ) :
    pencilFinite a b c r ↔ pencil a b c r := by
  unfold pencilFinite pencil
  rw [oddFinite_iff,mixedFinite_iff]

def hardFinite (a b c r : ℕ) : Prop :=
  ¬(deficit a b c % a = 0 ∨ deficit a b c % b = 0 ∨
      pencilFinite a b c r ∨ pencilFinite a c b r ∨ pencilFinite b c a r)

instance (a b c r : ℕ) : Decidable (hardFinite a b c r) := by
  unfold hardFinite
  infer_instance

theorem hardFinite_iff (a b c r : ℕ) :
    hardFinite a b c r ↔ hard a b c r := by
  unfold hardFinite hard
  rw [pencilFinite_iff,pencilFinite_iff,pencilFinite_iff]

/-- This point is NOT in the current hard window: do not spend a new certificate on it. -/
theorem notHard_13_13_32_97 : ¬ hard 13 13 32 97 := by
  intro h
  apply (hardFinite_iff 13 13 32 97).mpr h
  exact .inr (.inr (.inl (.inl (by decide +kernel))))

#print axioms oddFinite_iff
#print axioms mixedFinite_iff
#print axioms hardFinite_iff
#print axioms notHard_13_13_32_97
end RectangularH3.Backwards107.CurrentP71
