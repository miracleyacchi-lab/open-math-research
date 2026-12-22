import SmallDeficitInteriorThin0812

namespace RectangularH3.Backwards107

/-- The true a=4 unsaturated rank-top parameters, after the already
accepted interior reduction.  d measures r-2b, not c-b or E-L. -/
theorem four_interior_parameter0812 {b c : ℕ} (hs : Strict 4 b c)
    (hi : DirectSmallDeficitInterior0812 4 b c) :
    ∃ d : ℕ, 0<d ∧ d+3≤b ∧
      deficit 4 b c=2*b-d ∧ expected 4 b c=2*b+d ∧
      c=b+2+d+d*(d+4)/(2*b-d) ∧ 0<(2*b-d)%4 := by
  have hb := hs.ordered₁
  rcases hi with ⟨_,⟨s,hs0,_,he1|he2⟩,htop,_,_,hmod4,hmodb⟩
  all_goals
    have hL : L 4 b=b+2 := by unfold L; omega
    have hD : L 4 b+(b+1)=2*b+3 := by unfold L; omega
    have hFloor : 4*b*L 4 b/(2*b+3)≤2*b := by
      rw [hL]
      have h : 4*b*(b+2)/(2*b+3)<2*b+1 :=
        (Nat.div_lt_iff_lt_mul (by omega : 0<2*b+3)).mpr (by
          rw [←show 4*b*(b+2)+3=(2*b+1)*(2*b+3) by ring]
          omega)
      omega
    have hUp := (deficit_strict_range0258 hs).2
    rw [hD] at hUp
    have hE : deficit 4 b c≤2*b := hUp.trans hFloor
  · rw [hL] at he1
    have hne : deficit 4 b c≠2*b := by
      intro he
      rw [he,Nat.mul_mod_left] at hmodb
      omega
    let d := 2*b-deficit 4 b c
    let e := deficit 4 b c
    have hd : 0<d := by dsimp [d]; omega
    have hdb : d+3≤b := by dsimp [d]; omega
    have hde : e+d=2*b := by dsimp [e,d]; omega
    have he : e=2*b-d := by omega
    have hep : 0<e := by dsimp [e]; omega
    have hr : expected 4 b c=2*b+d := by
      dsimp [d]
      unfold deficit at *
      omega
    have hprod : expected 4 b c*L 4 b = d*(d+4)+(b+2+d)*e := by
      calc
        expected 4 b c*L 4 b = ((e+d)+d)*(b+2) := by rw [hr,hL,hde]
        _ = (b+2)*e+2*d*(b+2) := by ring
        _ = (b+2)*e+d*(e+d)+4*d := by rw [hde]; ring
        _ = d*(d+4)+(b+2+d)*e := by ring
    refine ⟨d,hd,hdb,he,hr,?_,?_⟩
    · rw [htop,hprod,show deficit 4 b c=e by rfl,Nat.add_mul_div_right _ _ hep,←he]
      omega
    · exact he ▸ hmod4
  · rw [hL] at he2
    omega

/-- For d=1, the exact formula collapses to the historical gap-three cut. -/
theorem four_shift_one0812 {b c d : ℕ} (hb : 4≤b) (hd : d=1)
    (hc : c=b+2+d+d*(d+4)/(2*b-d)) : c=b+3 := by
  subst d
  have h : 1*(1+4)/(2*b-1)=0 := Nat.div_eq_of_lt (by omega)
  rw [hc,h]

/-- The next rank class has gap four for every b≥8, with no enumeration. -/
theorem four_shift_two_wide0812 {b c d : ℕ} (hb : 8≤b) (hd : d=2)
    (hc : c=b+2+d+d*(d+4)/(2*b-d)) : c=b+4 := by
  subst d
  have h : 2*(2+4)/(2*b-2)=0 := Nat.div_eq_of_lt (by omega)
  rw [hc,h]

#print axioms four_interior_parameter0812
#print axioms four_shift_one0812
#print axioms four_shift_two_wide0812
end RectangularH3.Backwards107
