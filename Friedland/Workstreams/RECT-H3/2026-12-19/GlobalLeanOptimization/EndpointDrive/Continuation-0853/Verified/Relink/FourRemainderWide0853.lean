import FourInteriorParameter0812
import OfficialAdaptiveRemainder2258

namespace RectangularH3.Backwards107

/-- For a=4, the wide fixed low-excess branch lies in the already
accepted remainder cut. The only witness used is the true rank-top
integer surplus, not a new geometric construction. -/
theorem four_wide_remainder_hit0853 {b c s : ℕ}
    (he : deficit 4 b c=L 4 b+s)
    (hs : 3≤s) (hhalf : 2*s≤L 4 b)
    (htop : c=expected 4 b c*L 4 b/deficit 4 b c)
    (hwide : 4*s*(s+2)<b+s+2) :
    remainderActualHit2258 4 b c := by
  have hL : L 4 b=b+2 := by unfold L; omega
  have hE : deficit 4 b c=b+s+2 := by rw [he,hL]; omega
  have hR : expected 4 b c+s+2=3*b := by
    unfold deficit at hE
    have hab : expected 4 b c≤4*b := by omega
    omega
  have h8 : 8*s≤4*s*(s+2) := by nlinarith
  let C := 3*b-(4*s+2)
  have hC : C+4*s+2=3*b := by dsimp [C]; omega
  have hRC : expected 4 b c=C+3*s := by omega
  have hre : expected 4 b c*L 4 b =
      4*s*(s+2)+C*deficit 4 b c := by
    rw [hRC,hL,hE]
    nlinarith [congrArg (fun x : ℕ => s*x) hC]
  have hEp : 0<deficit 4 b c := by omega
  have hz : 4*s*(s+2)/deficit 4 b c=0 :=
    Nat.div_eq_of_lt (by rwa [hE])
  have hc : c=C := by
    rw [htop,hre,Nat.add_mul_div_right _ _ hEp,hz]
    omega
  have hslack : expected 4 b c*L 4 b-deficit 4 b c*c=4*s*(s+2) := by
    calc
      expected 4 b c*L 4 b-deficit 4 b c*c =
          expected 4 b c*L 4 b-deficit 4 b c*C :=
        congrArg (fun z : ℕ => expected 4 b c*L 4 b-deficit 4 b c*z) hc
      _ = 4*s*(s+2) := by rw [hre,Nat.mul_comm (deficit 4 b c) C]; omega
  have hrem : L 4 b%s<s := Nat.mod_lt _ (by omega)
  have hdiff : expected 4 b c-c=3*s := by omega
  have hd : deficit 4 b c-L 4 b=s := by omega
  unfold remainderActualHit2258
  dsimp
  rw [hd]
  refine ⟨hs,hhalf,?_⟩
  rw [hdiff,hslack]
  calc
    (3*s)*(L 4 b%s) ≤ (3*s)*s := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4*s*(s+2) := by nlinarith

#print axioms four_wide_remainder_hit0853
end RectangularH3.Backwards107
