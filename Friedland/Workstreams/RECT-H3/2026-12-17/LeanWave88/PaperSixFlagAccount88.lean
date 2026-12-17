import PaperSixMovementBudget82

/-! Count the whole nested flag rather than assume a smooth projection to
the enclosing plane. The uncharged record bound also covers q<flag cost. -/
namespace RectangularH3.Paper

theorem six_flag_account88 (b₀ E z g q p r c n count : ℕ)
    (w : ℕ) (hw : w≤b₀+10) (hg : g+w=z) (hn : 1≤n) (hp : p≤z)
    (hbranch : p=z ∨ p=c)
    (hcount : count+6*(b₀+10)*g =
      Fintype.card (SixCell76 b₀)*E+z*(E-z)+6*g*(z-g))
    (hrecord : Fintype.card (SixCell76 b₀)*E ≤ count)
    (hfree : Fintype.card (SixCell76 b₀)*E+q ≤ count+p*(z-p))
    (hjet : q+c*p = n+r*w) :
    6*(b₀+10-w)*g + (1+r*w-c*z) ≤ z*(E-z) := by
  have he : c*p+p*(z-p)=c*z := by
    rcases hbranch with h | h
    · simp [h]
    · subst p
      calc
        c*c+c*(z-c)=c*(c+(z-c)) := by rw [Nat.mul_add]
        _=c*z := by rw [Nat.add_comm c (z-c),Nat.sub_add_cancel hp]
  have hshift : q-p*(z-p)+c*z ≥ n+r*w := by omega
  have hgeneric : Fintype.card (SixCell76 b₀)*E+(q-p*(z-p))≤count := by omega
  exact six_motion_account82 b₀ E z g (q-p*(z-p)) r c n w hw hg hn count hcount hgeneric hshift

#print axioms six_flag_account88
end RectangularH3.Paper
