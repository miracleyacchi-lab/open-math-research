import Init
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}

def sheet (m w:Nat):Nat:=(2^(m*w)-1)/(2^w-1)
def row (w i z:Nat):Nat:=(z >>> (i*w)) &&& (2^w-1)
def rc (w z i j:Nat):Bool:=z.testBit (i*w+j)
def flags (m w z:Nat):Nat:=z &&& sheet m w
def step (m w z i j:Nat):Nat:=z ^^^ (flags m w (z >>> i) * row w j z)

theorem row_read (hj:j<w): (row w i z).testBit j=rc w z i j:=by
  unfold row rc
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj,Bool.and_true]

theorem row_lt (w i z:Nat):row w i z<2^w:=by
  unfold row
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem mul_sheet (m w:Nat) (hw:0<w):
    (2^w-1)*sheet m w+1=2^(m*w):=by
  have bp:=Nat.one_lt_two_pow (n:=w) (by omega)
  have val:∃q,(2^w-1)*q+1=2^(m*w):=by
    induction m with
    | zero=>exact ⟨0,by simp⟩
    | succ m ih=>
      obtain ⟨q,hq⟩:=ih
      refine ⟨2^w*q+1,?_⟩
      rw [Nat.succ_mul,Nat.pow_add,←hq,Nat.add_mul,Nat.one_mul,
        Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^w-1) (2^w),Nat.mul_comm (2^w) ((2^w-1)*q)]
      omega
  obtain ⟨q,hq⟩:=val
  unfold sheet
  rw [←hq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (show 0<2^w-1 by omega)]

theorem sheet_succ (m:Nat) (hw:0<w):
    sheet (m+1) w=2^w*sheet m w+1:=by
  have bp:=Nat.one_lt_two_pow (n:=w) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^w-1 by omega)
  have hi:=mul_sheet (m+1) w hw
  rw [Nat.succ_mul,Nat.pow_add,←mul_sheet m w hw,Nat.add_mul,Nat.one_mul] at hi
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^w-1) (2^w),
    Nat.mul_comm (2^w) ((2^w-1)*sheet m w)]
  omega

theorem flags_succ (m z:Nat) (hw:0<w):
    flags (m+1) w z=2^w*flags m w (z >>> w)+(if z.testBit 0 then 1 else 0):=by
  have bp:=Nat.one_lt_two_pow (n:=w) (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  unfold flags
  rw [sheet_succ m hw,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ bp,
    Nat.testBit_two_pow_mul_add _ (show (if z.testBit 0 then 1 else 0)<2^w by split <;>omega)]
  by_cases lt:j<w
  · rw [if_pos lt,if_pos lt]
    by_cases zero:j=0
    · subst j
      cases e:z.testBit 0 <;>simp
    have no:Nat.testBit 1 j=false:=by
      apply Nat.testBit_lt_two_pow
      exact Nat.one_lt_two_pow zero
    rw [no,Bool.and_false]
    split <;>simp [no]
  rw [if_neg lt,if_neg lt,Nat.testBit_and,Nat.testBit_shiftRight,
    show w+(j-w)=j by omega]

theorem flags_read (hi:i<m) (hj:j<w) (hy:y<2^w):
    rc w (flags m w z*y) i j=(z.testBit (i*w) && y.testBit j):=by
  induction m generalizing i z with
  | zero=>omega
  | succ m ih=>
    unfold rc
    rw [flags_succ m z (by omega),Nat.add_mul,Nat.mul_assoc,
      Nat.testBit_two_pow_mul_add _ (show (if z.testBit 0 then 1 else 0)*y<2^w by
        split <;>simp [hy,Nat.two_pow_pos])]
    cases i with
    | zero=>
      rw [Nat.zero_mul,Nat.zero_add,if_pos hj]
      cases e:z.testBit 0 <;>simp
    | succ i=>
      rw [Nat.succ_mul,if_neg (show ¬i*w+w+j<w by omega),
        show i*w+w+j-w=i*w+j by omega]
      have u:=ih (i:=i) (z:=z >>> w) (by omega)
      rw [Nat.testBit_shiftRight,Nat.add_comm w (i*w)] at u
      exact u

theorem entry147 (hi:i<m) (hj:j<w) (p q:Nat):
    rc w (step m w z p q) i j=(rc w z i j ^^ (rc w z i p && rc w z q j)):=by
  change (z ^^^ (flags m w (z >>> p) * row w q z)).testBit (i*w+j)=_
  rw [Nat.testBit_xor]
  have bit:=flags_read (z:=z >>> p) hi hj (row_lt w q z)
  rw [Nat.testBit_shiftRight,Nat.add_comm p (i*w),row_read hj] at bit
  unfold rc at *
  rw [bit]

#print axioms entry147
end RectangularH3.U2Jan.Binary
