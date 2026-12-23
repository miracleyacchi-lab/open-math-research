import FourCyclicSchedule1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial

/-- In the divisible/whole-column branch of §6.11 use all d rows, each
receiving a positive number of complete columns at most q. -/
theorem whole_width_budget1405 {k d q:ℕ} (hd:0<d) (hk:d≤k) (hcap:k≤q*d) :
    ∃ W:Fin d→ℕ, (∀j,0<W j ∧ W j≤q) ∧ (∑j,W j)=k := by
  let p:=k/d
  let r:=k%d
  let W:=carryDegrees1338 d p r
  have hp:0<p:=Nat.div_pos hk hd
  have hr:r<d:=Nat.mod_lt _ hd
  have hdec : p*d+r=k := by
    have h:=Nat.mod_add_div k d
    change r+d*p=k at h
    simpa only [Nat.add_comm,Nat.mul_comm] using h
  have hpq:p≤q := by
    by_contra! hn
    have hmul:=Nat.mul_le_mul_right d (show q+1≤p by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega
  refine ⟨W,?_,(carryDegrees_sum1338 hr.le).trans hdec⟩
  intro j
  refine ⟨carryDegrees_pos1338 hp j,?_⟩
  unfold W carryDegrees1338
  by_cases hj:j.val<d-r
  · rw [if_pos hj];exact hpq
  · rw [if_neg hj]
    have hr0:0<r := by have :=j.isLt;omega
    by_contra! hn
    have he:p=q:=by omega
    rw [he] at hdec
    omega

/-- Every row may read any width≤q polynomial using the same root roster.
This is the pure whole-column reader needed when the actual split has no
crossing column. -/
theorem whole_width_root_test1405 {l q v N:ℕ} (hq:0<q) (hvl:v<l) (hN:N≤q)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0) (g:Fin l→ℂ[X])
    (hf:∀i,((cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v))*ᵥg) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v))*ᵥg) i)<N) :
    cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v)*ᵥg=0 :=
  cyclic_width_le_q_zero1338 hq hN _ β hβ g hf

#print axioms whole_width_budget1405
#print axioms whole_width_root_test1405
end RectangularH3.Four.V24
