import U4OriginalNearSquareParityCycleDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2000000

/-- V24 §6.130: cumulative point counts and a bounded even discrepancy.
Use one-dimensional slices and keep the last discrepancy as slack. -/
theorem roundedSlices {c L E r lo hi : ℕ} [NeZero c] (hc : 3≤c) (hl : 0<L)
    (par : L%2=1 ∨ E%2=0) (rank : c*E≤r*L)
    (bot : (lo+1)*L≤E) (top : E+2*L+(r*L-c*E) ≤ (hi+1)*L) :
    ∃ K F : Fin c → ℕ, (∑ i, K i)=r ∧
      ∀ i, lo≤K i ∧ K i≤hi ∧ F i<L ∧ E+2*F i≤L*K i+2*F (finRotate c i) := by
  obtain ⟨n,d,eq⟩ : ∃ n d : ℕ, E=L*n+2*d := by
    by_cases e : E%2=0
    · exact ⟨0,E/2,by rw [Nat.mul_zero];omega⟩
    have h : L≤E := by have := Nat.mul_le_mul_right L (show 1≤lo+1 by omega);omega
    exact ⟨1,(E-L)/2,by rw [Nat.mul_one];omega⟩
  let P (j : ℕ) := if j=c then r else n*j+2*(d*j/L)
  let F (j : ℕ) := d*j%L
  let K (j : ℕ) := P (j+1)-P j
  have bill (j : ℕ) (h : j<c) : j*E=L*P j+2*F j := by
    unfold P F
    rw [if_neg h.ne,eq]
    nlinarith only [Nat.div_add_mod (d*j) L]
  have f (j : ℕ) : F j<L := Nat.mod_lt _ hl
  have step (j : ℕ) (h : j<c) :
      j.succ*E + (if j+1=c then r*L-c*E else 0) = L*P (j+1)+2*F ((j+1)%c) := by
    by_cases b : j+1=c
    · rw [show j.succ=c from b,if_pos b,b,Nat.mod_self]
      simp only [P,if_pos rfl,F,Nat.zero_mod,mul_zero,add_zero]
      rw [Nat.add_sub_of_le rank,Nat.mul_comm]
    rw [if_neg b,add_zero,Nat.mod_eq_of_lt (show j+1<c by omega)]
    exact bill _ (by omega)
  have plus (j : ℕ) (h : j<c) : P (j+1)=P j+K j ∧ lo≤K j ∧ K j≤hi ∧
      E+2*F j≤L*K j+2*F ((j+1)%c) := by
    have s := step j h
    rw [Nat.succ_mul] at s
    have z := bill j h
    have fl := f j
    have fr := f ((j+1)%c)
    have b : P j+lo≤P (j+1) := by
      by_contra! t
      have v := Nat.mul_le_mul_left L (show P (j+1)+1≤P j+lo by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add L (P j),Nat.mul_comm L lo] at v
      rw [Nat.add_mul,one_mul] at bot
      omega
    have val : P (j+1)=P j+K j := (Nat.add_sub_of_le (show P j≤P (j+1) by omega)).symm
    rw [val,Nat.mul_add] at s
    refine ⟨val,by omega,?_,by omega⟩
    by_contra! t
    have v := Nat.mul_le_mul_left L (show hi+1≤K j by omega)
    rw [Nat.mul_comm L (hi+1)] at v
    split at s <;> omega
  refine ⟨fun i => K i.val,fun i => F i.val,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range K c,Finset.sum_range_induction K P
      (by simp [P,show 0≠c by omega]) c (fun j h => (plus j h).1)]
    simp [P]
  intro i
  have iv : Fin.ofNat c i.val=i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  have nv : finRotate c i = Fin.ofNat c (i.val+1) := by
    rw [←original_ruler_rotate_fin738,iv]
  rw [nv]
  have h := (plus i.val i.isLt).2
  exact ⟨h.1,h.2.1,f _,h.2.2⟩
#check @roundedSlices
#print axioms roundedSlices
end RectangularH3.V24Central
