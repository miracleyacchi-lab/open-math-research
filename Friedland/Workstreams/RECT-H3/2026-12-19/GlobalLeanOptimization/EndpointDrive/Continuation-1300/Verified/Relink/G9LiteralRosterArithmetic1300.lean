import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9

private theorem mul_width_succ1300 (v t : Nat) (ht : 1 ≤ t) :
    v*t = (t-1)*v+v := by
  have he : t = t-1+1 := by omega
  calc
    v*t = v*(t-1+1) := congrArg (fun s => v*s) he
    _ = (t-1)*v+v := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm v]

/-- The actual ordinary/full/special roster is determined by a single divmod
once the G9 equality-band parameter t is fixed.  This uses Nat subtraction,
and the right side includes the no-underflow conditions for R-c and c-1-v. -/
theorem g9_literal_roster_iff_divmod1300 {R c t lower : Nat} (ht : 3 ≤ t) :
    (∃ u q v : Nat,
      R = u+(t-q)+v*t ∧ c = u+1+v ∧ 1≤q ∧ q≤t-2 ∧ lower≤v) ↔
    (c≤R ∧ 1≤(R-c)%(t-1) ∧ lower≤(R-c)/(t-1) ∧ (R-c)/(t-1)+1≤c) := by
  have hp : 0 < t-1 := by omega
  constructor
  · rintro ⟨u,q,v,hR,hc,hq,hqt,hl⟩
    have hm := mul_width_succ1300 v t (by omega)
    have hd : R-c = (t-q-1)+(t-1)*v := by omega
    have hlt : t-q-1 < t-1 := by omega
    have hr : (R-c)%(t-1) = t-q-1 := by
      rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hv : (R-c)/(t-1) = v := by
      rw [hd, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hcR,hrem,hl,hvc⟩
    let v := (R-c)/(t-1)
    let p := (R-c)%(t-1)
    let q := t-1-p
    let u := c-1-v
    have hd : p+(t-1)*v = R-c := Nat.mod_add_div _ _
    have hp' : p<t-1 := Nat.mod_lt _ hp
    have hm := mul_width_succ1300 v t (by omega)
    exact ⟨u,q,v,by dsimp [u,q,v,p] at *; omega,
      by dsimp [u,v] at *; omega, by dsimp [q,p] at *; omega,
      by dsimp [q,p] at *; omega, hl⟩

/-- Any Eq-band point of the wide G9 range lies outside the old
small-deficit leaf. The result concerns arithmetic only, not live Scope. -/
theorem g9_wide_not_small_deficit1300 {a b L t E : Nat}
    (ha : 2*t+1≤a) (ht : 6≤t) (hL : L+2=a+b) (hwide : 4*t≤L)
    (hE : E=t*(L-t+1)) : 3*b<E := by
  have hmult := Nat.mul_le_mul_right (L-t+1) ht
  omega

end RectangularH3.ThirdG9
