import Target

namespace RectangularH3.Boundary.Matching

/-- The largest common number of private marks per slice permitted by
the doubled rectangle and the literal labels. -/
def maxOwners (a b c r : ℕ) : ℕ :=
  min (a/2) (min (b/2) (r/c))

def Gate (a b c r : ℕ) : Prop :=
  a*b≤r+maxOwners a b c r*L a b

def Covers (a b c : ℕ) : Prop :=
  let r := expected a b c
  Gate a b c r ∨ Gate a c b r ∨ Gate b c a r

theorem max_owner_fits {a b c r : ℕ} (hc : 0<c) :
    let t := maxOwners a b c r
    2*t≤a ∧ 2*t≤b ∧ c*t≤r := by
  intro t
  have ha : t≤a/2 := min_le_left .. 
  have hb : t≤b/2 := (min_le_right ..).trans (min_le_left ..)
  have hr : t≤r/c := (min_le_right ..).trans (min_le_right ..)
  exact ⟨by omega,by omega,by
    have H := (Nat.le_div_iff_mul_le hc).mp hr
    simpa [Nat.mul_comm c t] using H⟩

theorem gate_iff_exists {a b c r : ℕ} (hc : 0<c) :
    Gate a b c r ↔ ∃ t, 2*t≤a ∧ 2*t≤b ∧ c*t≤r ∧ a*b≤r+t*L a b := by
  constructor
  · intro h
    have ⟨ha,hb,hc'⟩ := max_owner_fits (a:=a) (b:=b) (r:=r) hc
    exact ⟨maxOwners a b c r,ha,hb,hc',h⟩
  · rintro ⟨t,ha,hb,hc',h⟩
    have ht : t≤maxOwners a b c r := le_min (by omega) (le_min (by omega)
      ((Nat.le_div_iff_mul_le hc).mpr (by rwa [Nat.mul_comm])))
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)

#print axioms gate_iff_exists
end RectangularH3.Boundary.Matching
