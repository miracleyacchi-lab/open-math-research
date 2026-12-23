import EarlyBalancedOwners100
import Mathlib.Algebra.Group.Fin.Basic
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The balanced floor owner word is periodic, including a wraparound at the
original cyclic label, and its finite-window sum telescopes. -/
theorem balanced_owner_nat_periodic0853 {a R : ℕ} (ha : 0<a) (i : ℕ) :
    balancedOwner100 a R ⟨i%a,Nat.mod_lt i ha⟩ =
      ((i+1)*R)/a - (i*R)/a := by
  let u:=i%a
  let t:=i/a
  have hi : i=a*t+u := by
    dsimp [u,t]
    rw [Nat.add_comm,Nat.mod_add_div]
  have h0 : (i*R)/a=t*R+u*R/a := by
    calc
      _=(a*(t*R)+u*R)/a := by
        congr 1
        conv_lhs => rw [hi]
        ring
      _=_ := Nat.mul_add_div ha _ _
  have h1 : ((i+1)*R)/a=t*R+(u+1)*R/a := by
    calc
      _=(a*(t*R)+(u+1)*R)/a := by
        congr 1
        conv_lhs => rw [hi]
        ring
      _=_ := Nat.mul_add_div ha _ _
  change ((u+1)*R)/a-u*R/a=_
  rw [h0,h1]
  omega

theorem balanced_owner_shift0853 {a R : ℕ} [NeZero a] (i : Fin a) (j : ℕ) :
    balancedOwner100 a R (i+Fin.ofNat a j) =
      ((i.val+j+1)*R)/a - ((i.val+j)*R)/a := by
  have h : (i+Fin.ofNat a j).val=(i.val+j)%a := by
    rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]
  have hF : i+Fin.ofNat a j=⟨(i.val+j)%a,Nat.mod_lt _ i.pos⟩ := Fin.ext h
  rw [hF]
  exact balanced_owner_nat_periodic0853 i.pos _

theorem balanced_owner_window0853 {a R : ℕ} [NeZero a] (i : Fin a) (n : ℕ) :
    (∑ j : Fin n, balancedOwner100 a R (i+Fin.ofNat a j.val))=
      ((i.val+n)*R)/a - (i.val*R)/a := by
  simp_rw [balanced_owner_shift0853]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ=>((i.val+j+1)*R)/a-((i.val+j)*R)/a) n]
  exact Finset.sum_range_tsub (f:=fun j=>((i.val+j)*R)/a)
    (fun j k h => Nat.div_le_div_right (Nat.mul_le_mul_right R (Nat.add_le_add_left h i.val))) n

theorem balanced_owner_window_bounds0853 {a R : ℕ} [NeZero a] (i : Fin a) (n : ℕ) :
    (n*R)/a ≤ (∑ j : Fin n, balancedOwner100 a R (i+Fin.ofNat a j.val)) ∧
      (∑ j : Fin n, balancedOwner100 a R (i+Fin.ofNat a j.val))≤(n*R)/a+1 := by
  rw [balanced_owner_window0853]
  simpa only [Nat.add_mul] using floor_increment100 i.pos (i.val*R) (n*R)

#print axioms balanced_owner_nat_periodic0853
#print axioms balanced_owner_shift0853
#print axioms balanced_owner_window0853
#print axioms balanced_owner_window_bounds0853
end RectangularH3.EarlyTransport46
