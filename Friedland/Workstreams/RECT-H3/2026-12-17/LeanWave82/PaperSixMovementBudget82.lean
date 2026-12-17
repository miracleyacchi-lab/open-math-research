import PaperSixFreeCount82

/-! The final arithmetic accounting for SMALL_SEAM (3). The lower bound on
the actual moving family and its geometric incidence upper bound must be
supplied separately. -/
namespace RectangularH3.Paper

theorem six_motion_account82 (b₀ E z g movement r c n : ℕ)
    (w : ℕ) (hw : w ≤ b₀+10) (hg : g+w=z) (hn : 1≤n)
    (count : ℕ)
    (hcount : count + 6*(b₀+10)*g =
      Fintype.card (SixCell76 b₀)*E + z*(E-z) + 6*g*(z-g))
    (hgeneric : Fintype.card (SixCell76 b₀)*E + movement ≤ count)
    (hmotion : n+r*w ≤ movement+c*z) :
    6*(b₀+10-w)*g + (1+r*w-c*z) ≤ z*(E-z) := by
  have hzw : z-g=w := by omega
  rw [hzw] at hcount
  have hm : (1+r*w-c*z) ≤ movement := by omega
  have hs : 6*(b₀+10-w)*g + 6*g*w = 6*(b₀+10)*g := by
    calc
      _ = 6*((b₀+10-w)+w)*g := by ring
      _ = _ := by rw [Nat.sub_add_cancel hw]
  omega

#print axioms six_motion_account82
end RectangularH3.Paper
