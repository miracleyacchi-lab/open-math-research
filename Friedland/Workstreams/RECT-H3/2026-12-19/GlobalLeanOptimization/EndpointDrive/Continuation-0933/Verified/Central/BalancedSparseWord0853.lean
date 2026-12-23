import BalancedOwnerWindow0853
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Six consecutive bits of a word whose zeros are separated by two or
three ones. Exactly seven words, not a parameter-dependent owner loop. -/
def SparseWord6Allowed0853 (w : Fin 6→Fin 2) : Prop :=
  2≤(w 0).val+(w 1).val+(w 2).val ∧
  2≤(w 1).val+(w 2).val+(w 3).val ∧
  2≤(w 2).val+(w 3).val+(w 4).val ∧
  2≤(w 3).val+(w 4).val+(w 5).val ∧
  (w 0).val+(w 1).val+(w 2).val+(w 3).val≤3 ∧
  (w 1).val+(w 2).val+(w 3).val+(w 4).val≤3 ∧
  (w 2).val+(w 3).val+(w 4).val+(w 5).val≤3

instance sparseWord6AllowedDecidable0853 (w : Fin 6→Fin 2) :
    Decidable (SparseWord6Allowed0853 w) := by
  unfold SparseWord6Allowed0853
  infer_instance

theorem sparse_word6_seven_cases0853 (w : Fin 6→Fin 2) :
    SparseWord6Allowed0853 w ↔
      w = ![0,1,1,0,1,1] ∨ w = ![0,1,1,1,0,1] ∨
      w = ![1,0,1,1,0,1] ∨ w = ![1,0,1,1,1,0] ∨
      w = ![1,1,0,1,1,0] ∨ w = ![1,1,0,1,1,1] ∨
      w = ![1,1,1,0,1,1] := by
  revert w
  decide +kernel

def balancedOwnerBit0853 (a R : ℕ) (i : Fin a) : Fin 2 :=
  if R/a<balancedOwner100 a R i then 1 else 0

theorem balanced_owner_bit_read0853 {a R : ℕ} (ha : 0<a) (i : Fin a) :
    balancedOwner100 a R i=R/a+(balancedOwnerBit0853 a R i).val := by
  have h:=balanced_owner_bounds100 (R:=R) ha i
  unfold balancedOwnerBit0853
  split <;> simp_all <;> omega

def balancedSparseWord0853 (a R : ℕ) (i : Fin a) : Fin 6→Fin 2 :=
  fun j=>balancedOwnerBit0853 a R ((finRotate a)^[j.val] i)

private theorem rotate_nat_lt0853 {a : ℕ} [NeZero a] (i : Fin a) {j : ℕ} (hj : j<a) :
    (finRotate a)^[j] i=i+Fin.ofNat a j := by
  have h : Fin.ofNat a j=(⟨j,hj⟩:Fin a) := by
    apply Fin.ext
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt hj]
  rw [h]
  exact congrFun (finCycle_eq_finRotate_iterate (k:=(⟨j,hj⟩:Fin a))).symm i

private theorem owner_window3_read0853 {a R : ℕ} [NeZero a] (ha : 7≤a) (i : Fin a) :
    (∑ j : Fin 3, balancedOwner100 a R (i+Fin.ofNat a j.val)) =
      balancedOwner100 a R i+
      balancedOwner100 a R (finRotate a i)+
      balancedOwner100 a R (finRotate a (finRotate a i)) := by
  have h (j : Fin 3) : i+Fin.ofNat a j.val=(finRotate a)^[j.val] i :=
    (rotate_nat_lt0853 i (by have := j.isLt; omega)).symm
  simp_rw [h]
  simp [Fin.sum_univ_succ,Nat.add_assoc]

private theorem owner_window4_read0853 {a R : ℕ} [NeZero a] (ha : 7≤a) (i : Fin a) :
    (∑ j : Fin 4, balancedOwner100 a R (i+Fin.ofNat a j.val)) =
      balancedOwner100 a R i+
      balancedOwner100 a R (finRotate a i)+
      balancedOwner100 a R (finRotate a (finRotate a i))+
      balancedOwner100 a R (finRotate a (finRotate a (finRotate a i))) := by
  have h (j : Fin 4) : i+Fin.ofNat a j.val=(finRotate a)^[j.val] i :=
    (rotate_nat_lt0853 i (by have := j.isLt; omega)).symm
  simp_rw [h]
  simp [Fin.sum_univ_succ,Nat.add_assoc]

/-- For density of the high owner in [2/3,3/4), the original cyclic
balanced word satisfies the short binary window condition uniformly. -/
theorem balanced_sparse_word_allowed0853 {a R : ℕ} [NeZero a] (ha : 7≤a)
    (hlo : 2*a≤3*(R%a)) (hhi : 4*(R%a)<3*a) (i : Fin a) :
    SparseWord6Allowed0853 (balancedSparseWord0853 a R i) := by
  let m:=R/a
  let r:=R%a
  let B:=balancedOwnerBit0853 a R
  have ha0 : 0<a := by omega
  have hR : R=a*m+r := by dsimp [m,r]; rw [Nat.add_comm,Nat.mod_add_div]
  change 2*a≤3*r at hlo
  change 4*r<3*a at hhi
  have h3 : 3*m+2≤3*R/a := by
    have hf : 3*R=a*(3*m)+3*r := by rw [hR,Nat.mul_add]; congr 1; ac_rfl
    rw [hf,Nat.mul_add_div ha0]
    have hq : 2≤3*r/a := (Nat.le_div_iff_mul_le ha0).2 (by omega)
    omega
  have h4 : 4*R/a≤4*m+2 := by
    have hf : 4*R=a*(4*m)+4*r := by rw [hR,Nat.mul_add]; congr 1; ac_rfl
    rw [hf,Nat.mul_add_div ha0]
    have hq : 4*r/a<3 := (Nat.div_lt_iff_lt_mul ha0).2 (by omega)
    omega
  have hbit (u : Fin a) : balancedOwner100 a R u=m+(B u).val :=
    balanced_owner_bit_read0853 ha0 u
  have t3 (u : Fin a) : 2≤(B u).val+(B (finRotate a u)).val+
      (B (finRotate a (finRotate a u))).val := by
    have h:=(balanced_owner_window_bounds0853 (R:=R) u 3).1
    rw [owner_window3_read0853 ha] at h
    simp_rw [hbit] at h
    omega
  have t4 (u : Fin a) : (B u).val+(B (finRotate a u)).val+
      (B (finRotate a (finRotate a u))).val+
      (B (finRotate a (finRotate a (finRotate a u)))).val≤3 := by
    have h:=(balanced_owner_window_bounds0853 (R:=R) u 4).2
    rw [owner_window4_read0853 ha] at h
    simp_rw [hbit] at h
    omega
  unfold SparseWord6Allowed0853
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t3 i
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t3 (finRotate a i)
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t3 (finRotate a (finRotate a i))
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t3 (finRotate a (finRotate a (finRotate a i)))
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t4 i
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t4 (finRotate a i)
  · simpa [balancedSparseWord0853,B,Function.iterate_succ_apply'] using t4 (finRotate a (finRotate a i))

#print axioms sparse_word6_seven_cases0853
#print axioms balanced_sparse_word_allowed0853
end RectangularH3.EarlyTransport46
