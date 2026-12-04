import Mathlib

namespace ResearchVerification

/-- Arithmetic after packing at most b copies of every positive coordinate. -/
theorem leafBudgetPackedWeight (r b k t W : ℕ)
    (hr : r = b*k+t) (ht : t ≤ b)
    (hW : b*k*(k+1)+2*t*(k+1) ≤ 2*W) :
    r*r+b*r ≤ 2*b*W := by
  have ht' : t*t ≤ b*t := Nat.mul_le_mul_right t ht
  calc
    r*r+b*r = (b*k+t)*(b*k+t)+b*(b*k+t) := by rw [hr]
    _ ≤ b*(b*k*(k+1)+2*t*(k+1)) := by nlinarith only [ht']
    _ ≤ b*(2*W) := Nat.mul_le_mul_left b hW
    _ = 2*b*W := by ring

/-- Arithmetic conversion of the area/rank lower bound on squared mass. -/
theorem leafBudgetMixedCube (r V W S : ℝ)
    (hV : 0 < V) (hW : 0 < W) (hS0 : 0 ≤ S)
    (hS : S ≤ 2*V*W) (hSq : 8*V*W*r^3 ≤ 9*S^2) :
    2*r^3 ≤ 9*V*W := by
  have hVW : 0 < V*W := mul_pos hV hW
  have hs2 : S^2 ≤ (2*V*W)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hS)
      (show 0 ≤ 2*V*W+S by nlinarith only [hVW, hS0])
    nlinarith only [hh]
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (show 0 < 4*V*W by nlinarith only [hVW])
  nlinarith only [hSq, hs2, hp]

/-- Once the full-source log mass is close to n, the affine bound forces n<16*r*B. -/
theorem leafBudgetFullRootMass (n r B S : ℝ)
    (hn : 64 ≤ n) (hr : 1 ≤ r) (hB : 0 ≤ B) (_hS0 : 0 ≤ S)
    (hS : S^2 ≤ 2*n*(r*B)) (hmass : n-5 < 7*B+S) :
    n < 16*(r*B) := by
  by_contra! h
  have hBR : B ≤ r*B := by
    have hh := mul_nonneg (sub_nonneg.mpr hr) hB
    nlinarith only [hh]
  have hBn : B ≤ n/16 := by linarith
  have hS2 : S^2 ≤ n^2/8 := by
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ n/8 by linarith)
    nlinarith only [hh, hS]
  have hSle : S ≤ 3*n/8 := by
    by_contra! ht
    have hh := mul_pos (sub_pos.mpr ht) (show 0 < S+3*n/8 by linarith)
    nlinarith only [hh, hS2, sq_nonneg n]
  linarith

/-- The analogous arithmetic when the actual packet log mass is at least n/3. -/
theorem leafBudgetPacketRootMass (n r B S : ℝ)
    (hn : 0 < n) (hr : 1 ≤ r) (hB : 0 ≤ B) (_hS0 : 0 ≤ S)
    (hS : S^2 ≤ 2*n*(r*B)) (hmass : n/3 ≤ 7*B+S) :
    n < 64*(r*B) := by
  by_contra! h
  have hBR : B ≤ r*B := by
    have hh := mul_nonneg (sub_nonneg.mpr hr) hB
    nlinarith only [hh]
  have hBn : B ≤ n/64 := by linarith
  have hS2 : S^2 ≤ n^2/32 := by
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ n/32 by linarith)
    nlinarith only [hh, hS]
  have hSle : S ≤ 3*n/16 := by
    by_contra! ht
    have hh := mul_pos (sub_pos.mpr ht) (show 0 < S+3*n/16 by linarith)
    nlinarith only [hh, hS2, sq_nonneg n]
  linarith

end ResearchVerification

#print axioms ResearchVerification.leafBudgetPackedWeight
#print axioms ResearchVerification.leafBudgetMixedCube
#print axioms ResearchVerification.leafBudgetFullRootMass
#print axioms ResearchVerification.leafBudgetPacketRootMass
