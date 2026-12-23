import P36SmallDeficitInterior0812
namespace RectangularH3.Backwards107

/-- The entire first-axis four contribution to the actual rank-top root
is governed by the already accepted small-deficit interior condition.
This uses the strict-domain deficit upper bound, not a bounded sweep. -/
theorem four_p36_rank_top_interior0853 {b c : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterSeven77170711 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c)) :
    DirectSmallDeficitInterior0812 4 b c := by
  apply p36_small_deficit_interior0812 hs hp htop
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
  omega

#print axioms four_p36_rank_top_interior0853
end RectangularH3.Backwards107
