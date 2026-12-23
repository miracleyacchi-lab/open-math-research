import BalancedSparseWord0853
namespace RectangularH3.EarlyTransport46
/-- All possible phase windows in length six. The phase is a single integer
in [0,a); no enumeration of the a owner labels is required. -/
def PhaseWord6Allowed1015 (a R : ℕ) (w : Fin 6 → Fin 2) : Prop :=
  ∃ p : ℕ, p<a ∧ ∀ n : Fin 6,
    R/a+(w n).val = (p+(n.val+1)*R)/a-(p+n.val*R)/a

theorem balanced_phase_word_allowed1015 {a R : ℕ} [NeZero a]
    (ha : 7≤a) (i : Fin a) :
    PhaseWord6Allowed1015 a R (balancedSparseWord0853 a R i) := by
  let p:=i.val*R%a
  let v:=i.val*R/a
  have ha0 : 0<a := by omega
  have hI : i.val*R=a*v+p := by
    dsimp [p,v]
    rw [Nat.add_comm,Nat.mod_add_div]
  have hd (n : ℕ) : ((i.val+n)*R)/a=v+(p+n*R)/a := by
    rw [Nat.add_mul,hI]
    rw [Nat.add_assoc,Nat.mul_add_div ha0]
  refine ⟨p,Nat.mod_lt _ ha0,?_⟩
  intro n
  have hlt : n.val<a := by have := n.isLt; omega
  have hN : Fin.ofNat a n.val=⟨n.val,hlt⟩ := by
    apply Fin.ext
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt hlt]
  have hrot : (finRotate a)^[n.val] i=i+Fin.ofNat a n.val := by
    rw [hN]
    exact congrFun (finCycle_eq_finRotate_iterate (k:=(⟨n.val,hlt⟩:Fin a))).symm i
  change R/a+(balancedOwnerBit0853 a R ((finRotate a)^[n.val] i)).val=_
  rw [←balanced_owner_bit_read0853 ha0,hrot,balanced_owner_shift0853]
  rw [show i.val+n.val+1=i.val+(n.val+1) by omega,hd,hd]
  omega

#print axioms balanced_phase_word_allowed1015
end RectangularH3.EarlyTransport46
