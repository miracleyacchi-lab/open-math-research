import OddFourBlockData2159
import OuterShiftBudget2033
import ThirdFourFiniteDelivery102
import Mathlib.Tactic.Linarith

namespace RectangularH3.EarlyTransport46.OddFourBlock2159
open scoped BigOperators

private def T (h : ℕ) (g : Fin 4) : ℕ := h*4-U g-U (g-1)

private theorem localU : ∀ i : Fin 4, U i ≤ 1 := by decide +kernel
private theorem localPrev : ∀ i : Fin 4, 1≤U i+U (i-1) := by decide +kernel
private theorem localWidth : ∀ i : Fin 4, (D i).val=U i+U (i+1)-1 ∧ 1≤U i+U (i+1) := by decide +kernel

private theorem localSlot {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) (g : Fin 4) :
    (∑ j : Fin 2, (j.val+1)*((Q0 h m j g+T h g-1)/T h g))
       ≤ 2*m+1-(m+U g) := by
  let t := T h g
  have ht : 6≤t := by
    have ha := localU g
    have hb := localU (g-1)
    dsimp [t,T]
    omega
  have hz : (t-1)/t=0 := by apply Nat.div_eq_of_lt; omega
  have hcap (q : ℕ) (hq : q≤2*m) :
      2*((q+t-1)/t) ≤ m := by
    have hc := directFour_ceil_width102 (m:=2*m-1) (by decide : 0<6) ht (show q≤2*m-1+1 by omega)
    omega
  have hm0 := hcap m (by omega)
  have hm1 := hcap (m+1) (by omega)
  rw [show m+1+t-1=m+t by omega] at hm1
  have hhi := hcap (m+1+h) (by omega)
  have hlo := hcap (m+1-h) (by omega)
  change (∑ j : Fin 2, (j.val+1)*((Q0 h m j g+t-1)/t)) ≤ 2*m+1-(m+U g)
  rw [Fin.sum_univ_two]
  fin_cases g <;> norm_num [Q0,U,hz] <;> omega

private theorem localDemand {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) (g : Fin 4) :
    ((((2*m+1-(m+U g))*T h g : ℕ)):ℤ) -
      ((((h*4)*m+3*h)-(m+U g)-(m+U (g-1)) : ℕ):ℤ) ≤
    ((∑ j : Fin 2, j.val*Q0 h m j g : ℕ):ℤ) := by
  have hu := localU g
  have hv := localU (g-1)
  have hl := Nat.mul_le_mul_right m (show 4≤h*4 by omega)
  rw [Fin.sum_univ_two]
  unfold T
  simp only [Nat.cast_mul,Nat.cast_sub (show m+U g≤2*m+1 by omega),
    Nat.cast_sub (show U (g-1)≤h*4-U g by omega),
    Nat.cast_sub (show U g≤h*4 by omega),
    Nat.cast_sub (show m+U (g-1)≤(h*4)*m+3*h-(m+U g) by omega),
    Nat.cast_sub (show m+U g≤(h*4)*m+3*h by omega)]
  push_cast
  fin_cases g <;> norm_num [U,Q0]
  all_goals
    try rw [Nat.cast_sub (show h≤m+1 by omega)]
    push_cast
    nlinarith

theorem grid_odd_four_blocks2159 {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) :
    GridSpan (h*4) (2*m+1) (2*m+h*4) ((h*4)*m+3*h) := by
  let M (i : Fin (h*4)) := m+U (loc i)
  let d (i : Fin (h*4)) := D (loc i)
  let Q (j : Fin 2) (g : Fin (h*4)) := Q0 h m j (loc g)
  let plan := purePlans98_of_grouped_next d (A m) M Q Fin.val
    (fun i g => i≠g ∧ finRotate _ i≠g) (rows (by omega : h≤m+1)) cols
    (chunks hh hm) (legal (by omega : 1≤h))
  have hR : (∑ i,M i)=(h*4)*m+3*h := total m
  have hP (g : Fin (h*4)) : M ((finRotate _).symm g)=m+U (loc g-1) := by
    change m+U (loc ((finRotate _).symm g))=m+U (loc g-1)
    rw [loc_prev (by omega : 1≤h)]
  have hT (g : Fin (h*4)) : 2*m+h*4-(M g+M ((finRotate _).symm g))=T h (loc g) := by
    rw [hP]
    change 2*m+h*4-(m+U (loc g)+(m+U (loc g-1)))=T h (loc g)
    unfold T
    omega
  refine grid_of_canonical_pure_physical_plan101 (by omega : 3≤h*4) M
    (roster_of_count102 M hR) d Q Fin.val plan ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro g
    have hu := localU (loc g)
    change m+U (loc g)≤2*m+1
    omega
  · intro g
    have hu := localU (loc g)
    have hv := localU (loc ((finRotate _).symm g))
    change m+U (loc g)+(m+U (loc ((finRotate _).symm g)))<2*m+h*4
    omega
  · intro g
    have hp := localPrev (loc g)
    change 2*m+1 ≤ m+U (loc g)+(m+U (loc ((finRotate _).symm g)))
    rw [loc_prev (by omega : 1≤h)]
    omega
  · intro g
    have hp := localWidth (loc g)
    change 2*m+1-(m+U (loc (finRotate _ g)))+(D (loc g)).val = m+U (loc g)
    rw [loc_succ (by omega : 1≤h)]
    have hv := localU (loc g+1)
    omega
  · intro g j
    have hu := localU (loc g)
    have hv := localU (loc ((finRotate _).symm g))
    have hj := j.isLt
    change 2*j.val+1≤2*m+h*4-(m+U (loc g)+(m+U (loc ((finRotate _).symm g))))
    omega
  · intro g
    rw [hT]
    exact localSlot hh hm (loc g)
  · intro g
    rw [hR,hT,hP]
    exact localDemand hh hm (loc g)

#print axioms grid_odd_four_blocks2159
end RectangularH3.EarlyTransport46.OddFourBlock2159
