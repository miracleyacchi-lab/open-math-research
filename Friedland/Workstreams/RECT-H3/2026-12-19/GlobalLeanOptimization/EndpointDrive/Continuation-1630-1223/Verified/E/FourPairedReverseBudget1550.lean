import FourV24OddBudget1225
namespace RectangularH3.Four.V24
open scoped Nat
/-- The exact reverse-side budget §6.23.  Let n=b+D+1, K=k+1,
L'=l+1, d'=D+3 and a0=ceilDiv n L'. Rank a0 leaves at least d'-1
independent directions, hence at least δ additional directions.
This does not assert the generic fixed-rank map or quotient witness. -/
theorem paired_reverse_budget1550 {b D k l δ:ℕ}
    (hb:b=k+D+1) (hδ:0<δ) (hδD:δ≤D)
    (hk:D+3≤k) (hl:D+3≤l)
    (hEq:k*l=(b+D)*(D+2)+δ)
    (hRev:(k+1)*(l+1)+δ≤(D+3)*(b+D+1)) :
    let n:=b+D+1
    let K:=k+1
    let L':=l+1
    let d':=D+3
    let a0:=n ⌈/⌉ L'
    n*d'≥K*L'+δ ∧ n≤a0*L' ∧ a0≤K ∧
    d'-1≤K-a0 ∧ δ≤K-a0 ∧ δ≤b-a0 ∧ 2*(D+1)≤n-1 := by
  dsimp only
  let n:=b+D+1
  let a0:=n ⌈/⌉ (l+1)
  have hm:n≤a0*(l+1) := by
    have h : n≤(l+1)*a0 := (_root_.ceilDiv_le_iff_le_mul (by omega : 0<l+1)).mp le_rfl
    simpa [Nat.mul_comm] using h
  have ha:a0≤k-D-1 := by
    apply (_root_.ceilDiv_le_iff_le_mul (by omega : 0<l+1)).mpr
    by_cases hkk:D+4≤k
    · let x:=k-D-4
      have hx:k=D+4+x := by omega
      have hx':k-D-1=x+3 := by omega
      dsimp [n]
      rw [hx']
      have hprod := Nat.mul_le_mul_left (x+3) (show D+4≤l+1 by omega)
      nlinarith
    · have hk':k=D+3 := by omega
      have hl':3*D+1<l := by
        by_contra! hbad
        have hmul := Nat.mul_le_mul_left k hbad
        have hb':b=2*D+4 := by omega
        rw [hk',hb'] at hEq
        rw [hk'] at hmul
        nlinarith
      have he:k-D-1=2 := by omega
      dsimp [n]
      rw [he]
      omega
  have hrev : (k+1)*(l+1)+δ≤n*(D+3) := by dsimp [n];nlinarith
  change _∧_∧a0≤k+1∧D+3-1≤k+1-a0∧δ≤k+1-a0∧δ≤b-a0∧_
  refine ⟨hrev,hm,by omega,by omega,by omega,by omega, by dsimp[n];omega⟩

#print axioms paired_reverse_budget1550
end RectangularH3.Four.V24
