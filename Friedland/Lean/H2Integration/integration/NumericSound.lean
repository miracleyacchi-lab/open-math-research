import NumericRows
import SparseProduct

/-! Bind the executable checker to an actual right inverse.  In particular
the carry test does not assume that input words are valid encodings. -/
namespace Friedland.Word.Numeric
open Matrix Multiplication Sparse
set_option maxHeartbeats 3600000
set_option maxRecDepth 7000
noncomputable section

def mat (n:ℕ) (a:Array ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i j => (entry (a[i.val]?.getD 0) j.val : F)

theorem repeated (n b:ℕ) : lanes n b=pack n (fun _ => b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lanes,pack,ih]

theorem empty_word (n:ℕ) : pack n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,mul_zero,add_zero]

theorem single_digit (n:ℕ) (i:Fin n) :
    pack n (fun j => if i=j then 1008 else 0)=1008*B^i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pack,show ∀ j:Fin n,(0:Fin (n+1))≠j.succ from fun j => Ne.symm (Fin.succ_ne_zero j),empty_word]
    | succ i =>
      simp only [pack,Fin.succ_ne_zero,if_false,Fin.succ_inj,zero_add,Fin.val_succ,ih,pow_succ]
      ring

theorem identity_word (n:ℕ) (i:Fin n) :
    bits (fun j => -(1:Matrix (Fin n) (Fin n) F) i j)=1008 <<< (39*i.val) := by
  have he:(fun j => (-(1:Matrix (Fin n) (Fin n) F) i j).val)=
      (fun j => if i=j then 1008 else 0):=by
    funext j
    rw [Matrix.one_apply]
    by_cases h:i=j
    · rw [if_pos h,if_pos h]
      decide +kernel
    · rw [if_neg h,if_neg h,neg_zero,ZMod.val_zero]
  rw [bits,he,single_digit,Nat.shiftLeft_eq, pow_mul]

theorem dot_sum (w:ℕ) (x:Array ℕ) (r n:ℕ) :
    dot w x r n=∑ k:Fin n,entry r k.val*atRow x w k.val := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,ih,Fin.sum_univ_castSucc];rfl

theorem cert_rows (n:ℕ) (a x:Array ℕ) (hn:n≤262144) (hv:check n a x=true) :
    Matches (mat n a) (fun k => x[k.val]?.getD 0) (1:Matrix (Fin n) (Fin n) F)
      (fun _ => Finset.univ) := by
  intro i
  refine ⟨by simpa using hn,fun k hk => (hk (Finset.mem_univ _)).elim,?_⟩
  have ht:=at_index (test n a x) n hv i.val i.isLt
  unfold test at ht
  have h:=eq_of_beq ht
  have he (k:Fin n):((mat n a) i k).val=entry (a[i.val]?.getD 0) k.val:=by
    rw [mat,ZMod.val_natCast]
    exact Nat.mod_mod _ _
  simp only [mixRow,identity_word,he]
  simp only [dot_sum,atRow,repeated] at h
  exact h

theorem certified (n:ℕ) (a x:Array ℕ) (hn:n≤262144) (hv:check n a x=true) :
    mat n a * decode n (fun k:Fin n => x[k.val]?.getD 0) = 1 :=
  sound_rows _ _ _ _ (cert_rows n a x hn hv)
#print axioms cert_rows
#print axioms certified
end
end Friedland.Word.Numeric
