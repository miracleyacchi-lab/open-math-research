import FourInteriorParameter0812
namespace RectangularH3.Backwards107

/-- The actual unsaturated four-axis parameters, including the exact
division remainder and both already imposed Spare inequalities. -/
theorem four_interior_width_remainder0933 {b c : ℕ}
    (hs : Strict 4 b c) (hi : DirectSmallDeficitInterior0812 4 b c) :
    ∃ d q u : ℕ, 0<d ∧ d+3≤b ∧ deficit 4 b c=2*b-d ∧
      expected 4 b c=2*b+d ∧ q=d*(d+4)/(2*b-d) ∧
      c=b+2+d+q ∧ q<d ∧ 0<(2*b-d)%4 ∧
      u=d*(d+4)%(2*b-d) ∧ u+(2*b-d)*q=d*(d+4) ∧ u<2*b-d ∧
      expected 4 b c*L 4 b-deficit 4 b c*c=u ∧
      u<((2*b+d)%4)*(b+c-2) ∧ u<d*(c+2) ∧
      (q=0 ↔ d*(d+4)<2*b-d) := by
  obtain ⟨d,hd,hdb,he,hr,hc,hm⟩ := four_interior_parameter0812 hs hi
  let E := 2*b-d
  let q := d*(d+4)/E
  let u := d*(d+4)%E
  have hEp : 0<E := by dsimp [E]; omega
  have hsum : E+d=2*b := by dsimp [E]; omega
  have hL : L 4 b=b+2 := by unfold L; omega
  have hLB : L b c=b+c-2 := rfl
  have hLC : L 4 c=c+2 := by unfold L; omega
  have hp : expected 4 b c*L 4 b=d*(d+4)+(b+2+d)*E := by
    rw [hr,hL]
    nlinarith [congrArg (fun x : ℕ => (b+2+d)*x) hsum]
  have hu : (expected 4 b c*L 4 b)%deficit 4 b c=u := by
    rw [hp,he]
    exact Nat.add_mul_mod_self_right _ _ _
  have hRmod : expected 4 b c%b=d := by
    rw [hr,show 2*b+d=d+2*b by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : d<b)]
  have hU4 := hi.2.2.2.1
  have hUb := hi.2.2.2.2.1
  rw [hu,hr,hLB] at hU4
  rw [hu,hRmod,hLC] at hUb
  have hq : q<d := by
    apply (Nat.div_lt_iff_lt_mul hEp).mpr
    exact Nat.mul_lt_mul_of_pos_left (by dsimp [E]; omega) hd
  have hU : u+E*q=d*(d+4) := Nat.mod_add_div _ _
  have hlu : u<E := Nat.mod_lt _ hEp
  have hSlackEq : expected 4 b c*L 4 b=E*c+u := by
    calc
      _ = d*(d+4)+(b+2+d)*E := hp
      _ = (u+E*q)+(b+2+d)*E := by rw [hU]
      _ = E*(b+2+d+q)+u := by ring
      _ = E*c+u := by rw [hc]
  have hSlack : expected 4 b c*L 4 b-deficit 4 b c*c=u := by
    rw [hSlackEq,he]
    change E*c+u-E*c=u
    omega
  have hzero : q=0 ↔ d*(d+4)<E := by
    constructor
    · intro h
      have hq1 : q<1 := by omega
      simpa using (Nat.div_lt_iff_lt_mul hEp).mp hq1
    · exact Nat.div_eq_of_lt
  exact ⟨d,q,u,hd,hdb,he,hr,rfl,hc,hq,hm,rfl,hU,hlu,hSlack,hU4,hUb,hzero⟩

#print axioms four_interior_width_remainder0933
end RectangularH3.Backwards107
