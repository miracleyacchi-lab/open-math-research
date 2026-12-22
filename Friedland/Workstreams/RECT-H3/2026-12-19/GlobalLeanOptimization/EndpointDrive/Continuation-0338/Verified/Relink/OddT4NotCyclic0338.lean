import CyclicShiftNativeGate0338
import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped Nat BigOperators

theorem odd_t4_a7_rank_ten0338 {m : ℕ} (hm : 13≤m) (hu : m≤45) :
    expected 7 (2*m+1) (2*m+10)=7*m+10 := by
  unfold expected
  rw [show 7+(2*m+1)+(2*m+10)-2=4*m+16 by omega]
  apply (ceil_eq_iff (show 0<4*m+16 by omega) (show 0<7*m+10 by omega)).mpr
  rw [show 7*m+10-1=7*m+9 by omega]
  constructor <;> nlinarith only [hm,hu]

/-- For this nonmaximum odd fourth-diagonal rank, the old all-width size
gate allows only widths ≤2. The odd-cycle sum forces a width-one seam
where the insufficient weighted packet capacity contradicts m≥13.
This disproves the simpler gate, not GridSpan. -/
theorem odd_t4_a7_no_cyclic0338 {m : ℕ} (hm : 13≤m) (hu : m≤45) :
    ¬cyclicShiftNativeHit0338 7 (2*m+1) (2*m+10) := by
  rintro ⟨M,H⟩
  have hR := odd_t4_a7_rank_ten0338 hm hu
  have htot := H.total
  rw [hR] at htot
  let D : Fin 7→ℕ := cyclicWidth0338 (2*m+1) M
  have hpair (i : Fin 7) : M i+M (finRotate 7 i)=2*m+1+D i := by
    have hf := H.full (finRotate 7 i)
    rw [Equiv.symm_apply_apply] at hf
    change M i+M (finRotate 7 i)=2*m+1+(M i+M (finRotate 7 i)-(2*m+1))
    omega
  have hD (i : Fin 7) : D i≤2 := by
    have hs := H.size (finRotate 7 i) i
    rw [Equiv.symm_apply_apply] at hs
    change 2*D i+1≤2*m+10-(M (finRotate 7 i)+M i) at hs
    rw [Nat.add_comm (M (finRotate 7 i)) (M i),hpair i] at hs
    omega
  have h0 : M 0+M 1=2*m+1+D 0 := by simpa only [show finRotate 7 0=1 by decide] using hpair 0
  have h1 : M 1+M 2=2*m+1+D 1 := by simpa only [show finRotate 7 1=2 by decide] using hpair 1
  have h2 : M 2+M 3=2*m+1+D 2 := by simpa only [show finRotate 7 2=3 by decide] using hpair 2
  have h3 : M 3+M 4=2*m+1+D 3 := by simpa only [show finRotate 7 3=4 by decide] using hpair 3
  have h4 : M 4+M 5=2*m+1+D 4 := by simpa only [show finRotate 7 4=5 by decide] using hpair 4
  have h5 : M 5+M 6=2*m+1+D 5 := by simpa only [show finRotate 7 5=6 by decide] using hpair 5
  have h6 : M 6+M 0=2*m+1+D 6 := by simpa only [show finRotate 7 6=0 by decide] using hpair 6
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at htot
  change M 0+(M 1+(M 2+(M 3+(M 4+(M 5+M 6)))))=7*m+10 at htot
  have d0:=hD 0
  have d1:=hD 1
  have d2:=hD 2
  have d3:=hD 3
  have d4:=hD 4
  have d5:=hD 5
  have d6:=hD 6
  have low0 : 1≤D 0 := by omega
  have low1 : 1≤D 1 := by omega
  have low2 : 1≤D 2 := by omega
  have low3 : 1≤D 3 := by omega
  have low4 : 1≤D 4 := by omega
  have low5 : 1≤D 5 := by omega
  have low6 : 1≤D 6 := by omega
  have bound0 : m+1≤M 0 ∧ M 0≤m+2 := by omega
  have bound1 : m+1≤M 1 ∧ M 1≤m+2 := by omega
  have bound2 : m+1≤M 2 ∧ M 2≤m+2 := by omega
  have bound3 : m+1≤M 3 ∧ M 3≤m+2 := by omega
  have bound4 : m+1≤M 4 ∧ M 4≤m+2 := by omega
  have bound5 : m+1≤M 5 ∧ M 5≤m+2 := by omega
  have bound6 : m+1≤M 6 ∧ M 6≤m+2 := by omega
  have hb (i : Fin 7) : m+1≤M i ∧ M i≤m+2 := by
    fin_cases i <;> assumption
  have hOne : ∃ i,D i=1 := by
    by_contra! hn
    have e0:=hn 0
    have e1:=hn 1
    have e2:=hn 2
    have e3:=hn 3
    have e4:=hn 4
    have e5:=hn 5
    have e6:=hn 6
    omega
  obtain ⟨i,hi⟩:=hOne
  let g := finRotate 7 i
  let j := (thirdRotate102 7).symm g
  have hpg := hpair i
  rw [hi] at hpg
  have hMg : M g=m+1 := by dsimp [g];have := (hb i).1;have := (hb (finRotate 7 i)).1;omega
  have hMi : M i=m+1 := by have := (hb i).1; dsimp [g] at hMg;omega
  have hDel := H.delivery g
  change ((((2*m+1-M g)*(2*m+10-(M g+M ((finRotate 7).symm g))) : ℕ):ℤ)-
    ((expected 7 (2*m+1) (2*m+10)-M g-M ((finRotate 7).symm g):ℕ):ℤ))≤
      ((D j*M j : ℕ):ℤ) at hDel
  have hBack : (finRotate 7).symm g=i := Equiv.symm_apply_apply _ _
  rw [hBack,hMg,hMi,hR,show 2*m+1-(m+1)=m by omega,
      show 2*m+10-(m+1+(m+1))=8 by omega,
      show 7*m+10-(m+1)-(m+1)=5*m+8 by omega] at hDel
  have hBound : D j*M j≤2*(m+2) := Nat.mul_le_mul (hD j) (hb j).2
  have hB : ((D j*M j:ℕ):ℤ) ≤ ((2*(m+2):ℕ):ℤ) := by exact_mod_cast hBound
  push_cast at hB hDel
  omega

#print axioms odd_t4_a7_rank_ten0338
#print axioms odd_t4_a7_no_cyclic0338
end RectangularH3.Backwards107
