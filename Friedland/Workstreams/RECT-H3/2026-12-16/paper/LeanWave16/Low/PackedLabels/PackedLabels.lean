import InlineReduced15

/-!
# Multiplexing over all labels

Before: one parity calculation for each (q,t,i), each (q,t,j).
Here one XOR proves all r labels at once in a single word.
Only the stored *input* label transpose is tested bitwise.  The
quotient tests are exact equalities of all label words.
-/
namespace RectangularH3.QuotientBinary
open Binary (bit val bit_zero bit_accum bit_xor accum checkRange checked coeff)
open FastBinary (Tree)
open scoped BigOperators

def labelsCheck (x : ℕ) (tr : Tree) (n r : ℕ) :=
  checkRange (fun i =>
    checkRange (fun t => (tr.at i).testBit t == coeff x n t i) r) n

def labelU (d : Data) (Y : Tree) (b q i : ℕ) :=
  accum (fun j => if (d.proj.at q).testBit (i*b+j) then Y.at j else 0) b

def labelV (d : Data) (X : Tree) (a b q j : ℕ) :=
  accum (fun i => if (d.proj.at q).testBit (i*b+j) then X.at i else 0) a

def labelsRow (D : Reduced) (X Y : Tree) (a b q : ℕ) :=
  checkRange (fun i => D.uc.at (q*a+i) == labelU D.d Y b q i) a &&
  checkRange (fun j => D.vc.at (q*b+j) == labelV D.d X a b q j) b

theorem labelsU_correct {D : Reduced} {X Y : Tree} {a b q r : ℕ}
    (hy : labelsCheck D.d.y Y b r = true)
    (h : labelsRow D X Y a b q = true) (t : Fin r) (i : Fin a) :
    bit (D.uc.at (q*a+i)) t =
      ∑ j : Fin b, bit (D.d.proj.at q) (i.val*b+j.val) * val (coeff D.d.y b t j) := by
  unfold labelsCheck at hy
  unfold labelsRow at h
  rw [Bool.and_eq_true] at h
  have hu : D.uc.at (q*a+i) = labelU D.d Y b q i := eq_of_beq (checked h.1 i i.isLt)
  rw [hu,labelU,bit_accum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (Y.at j).testBit t = coeff D.d.y b t j :=
    eq_of_beq (checked (checked hy j j.isLt) t t.isLt)
  rw [bit_if_zero]
  simp only [bit,ht]

theorem labelsV_correct {D : Reduced} {X Y : Tree} {a b q r : ℕ}
    (hx : labelsCheck D.d.x X a r = true)
    (h : labelsRow D X Y a b q = true) (t : Fin r) (j : Fin b) :
    bit (D.vc.at (q*b+j)) t =
      ∑ i : Fin a, bit (D.d.proj.at q) (i.val*b+j.val) * val (coeff D.d.x a t i) := by
  unfold labelsCheck at hx
  unfold labelsRow at h
  rw [Bool.and_eq_true] at h
  have hv : D.vc.at (q*b+j) = labelV D.d X a b q j := eq_of_beq (checked h.2 j j.isLt)
  rw [hv,labelV,bit_accum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : (X.at i).testBit t = coeff D.d.x a t i :=
    eq_of_beq (checked (checked hx i i.isLt) t t.isLt)
  rw [bit_if_zero]
  simp only [bit,ht]

def labelBlock (D : Reduced) (a b q t : ℕ) : ℕ :=
  (accum (fun i => if (D.uc.at (q*a+i)).testBit t then D.d.u.at (t*a+i) else 0) a) ^^^
  (accum (fun j => if (D.vc.at (q*b+j)).testBit t then D.d.v.at (t*b+j) else 0) b)

def labelsOut (D : Reduced) (a b c r q k : ℕ) : ℕ :=
  accum (fun t => if coeff D.d.z c t k then labelBlock D a b q t else 0) r

theorem bit_labels {D : Reduced} {a b c e r : Nat}
    {X Y : Tree} (hx : labelsCheck D.d.x X a r = true)
    (hy : labelsCheck D.d.y Y b r = true)
    (h : ∀ q < e, labelsRow D X Y a b q = true) (q : Fin e) (k : Fin c) (l : Nat) :
    bit (labelsOut D a b c r q k) l = bit (projRow D.d a b c r q k) l := by
  rw [labelsOut,bit_accum,bit_projRow]
  simp only [labelBlock,bit_if_zero,bit_xor,bit_accum,val_testBit]
  simp_rw [labelsU_correct hy (h q q.isLt),labelsV_correct hx (h q q.isLt)]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin a))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin b)))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring
  · simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin b))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin a))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset (Fin a)))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro t _
    ring

#print axioms bit_labels
end RectangularH3.QuotientBinary
