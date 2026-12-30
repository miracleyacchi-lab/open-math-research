import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import Lean.Elab.Tactic.Omega

/- Exact natural positional encoder, no Boolean oracle or computed rank.
This is only arithmetic preparation for the original byte/flag verifier. -/
namespace RectangularH3.DotFBWeighted
open Finset

/-- Least significant digit first. -/
def digitEncode (B:ℕ) : ℕ → (ℕ→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+B*digitEncode B n (fun i=>f (i+1))

/-- True quotient of one low digit and a complete higher-digit block. -/
theorem digit_head_div (B x tail:ℕ) (hB:0<B) (hx:x<B) :
    (x+B*tail)/B=tail := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    rw [Nat.succ_mul,Nat.mul_comm tail B]
    omega
  · apply (Nat.le_div_iff_mul_le hB).mpr
    rw [Nat.mul_comm tail B]
    omega

/-- Every valid original digit is recovered using only literal Nat / and %. -/
theorem digit_decode (B n:ℕ) (f:ℕ→ℕ) (hB:0<B)
    (bounds:∀i,i<n→f i<B) (i:ℕ) (hi:i<n) :
    (digitEncode B n f / B^i)%B=f i := by
  induction n generalizing f i with
  | zero=>omega
  | succ n ih=>
    let T:=digitEncode B n (fun i=>f (i+1))
    have hx:f 0<B:=bounds 0 (Nat.zero_lt_succ n)
    have hdiv:(f 0+B*T)/B=T:=digit_head_div B (f 0) T hB hx
    cases i with
    | zero=>
      change ((f 0+B*T)/B^0)%B=f 0
      simp only [Nat.pow_zero,Nat.div_one]
      have hm:=Nat.mod_add_div (f 0+B*T) B
      rw [hdiv] at hm
      omega
    | succ i=>
      change ((f 0+B*T)/B^(i+1))%B=f (i+1)
      rw [Nat.pow_succ,Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul,hdiv]
      exact ih (fun j=>f (j+1)) (fun j hj=>bounds (j+1) (by omega)) i (by omega)

/-- The finite table extends by zero beyond its literal row count. -/
def finDigit (n:ℕ) (f:Fin n→ℕ) (i:ℕ):ℕ := if h:i<n then f ⟨i,h⟩ else 0

def encodeBytes (n:ℕ) (f:Fin n→ℕ):ℕ := digitEncode 256 n (finDigit n f)

/-- Exact original byte uses 2^(8i), not a new indexing convention. -/
theorem decode_bytes (n:ℕ) (f:Fin n→ℕ) (bound:∀i,f i<256) (i:Fin n) :
    (encodeBytes n f / 2^(8*i.val))%256=f i := by
  have hp:(256:ℕ)^i.val=2^(8*i.val):=by
    calc
      _=(2^8)^i.val:=rfl
      _=_:=(Nat.pow_mul 2 8 i.val).symm
  rw [←hp]
  have h:=digit_decode 256 n (finDigit n f) (by decide)
    (fun k hk=>by simpa [finDigit,hk] using bound ⟨k,hk⟩) i.val i.isLt
  simpa [encodeBytes,finDigit,i.isLt] using h

/-- True row-major flattened physical-cell bit, zero outside the rectangle. -/
def flatBit (b m:ℕ) (U:Fin b→Finset (Fin m)) (k:ℕ):ℕ :=
  if hi:k/m<b then
    if ht:k%m<m then (if (⟨k%m,ht⟩:Fin m)∈U ⟨k/m,hi⟩ then 1 else 0)
    else 0
  else 0

def encodeBits (b m:ℕ) (U:Fin b→Finset (Fin m)):ℕ := digitEncode 2 (b*m) (flatBit b m U)

theorem flat_bit_bound (b m:ℕ) (U:Fin b→Finset (Fin m)) (k:ℕ) : flatBit b m U k<2 := by
  unfold flatBit
  split <;> try decide
  split <;> try decide
  split <;> decide

/-- Flattening really is the original row-major `m*i+t` and its quotient/mod. -/
theorem flat_index (b m:ℕ) (hm:0<m) (i:Fin b) (t:Fin m) :
    m*i.val+t.val<b*m ∧ (m*i.val+t.val)/m=i.val ∧ (m*i.val+t.val)%m=t.val := by
  have hd : (m*i.val+t.val)/m=i.val:=by
    rw [Nat.add_comm]
    exact digit_head_div m t.val i.val hm t.isLt
  have hb:m*i.val+t.val<b*m:=by
    calc
      _<m*i.val+m:=Nat.add_lt_add_left t.isLt _
      _=m*(i.val+1):=(Nat.mul_succ _ _).symm
      _≤m*b:=Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.isLt)
      _=b*m:=Nat.mul_comm _ _
  have hmod:=Nat.mod_add_div (m*i.val+t.val) m
  rw [hd] at hmod
  exact ⟨hb,hd,by omega⟩

/-- Exact original bit divisor, every actual cell appears once. -/
theorem decode_bits (b m:ℕ) (U:Fin b→Finset (Fin m)) (hm:0<m) (i:Fin b) (t:Fin m) :
    (encodeBits b m U / 2^(m*i.val+t.val))%2=(if t∈U i then 1 else 0) := by
  obtain ⟨hi,hd,hr⟩:=flat_index b m hm i t
  have e:=digit_decode 2 (b*m) (flatBit b m U) (by decide)
    (fun k _=>flat_bit_bound b m U k) (m*i.val+t.val) hi
  change (encodeBits b m U / 2^(m*i.val+t.val))%2=flatBit b m U (m*i.val+t.val) at e
  rw [e]
  unfold flatBit
  simp [hd,hr,i.isLt,t.isLt]
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.digit_head_div
#print axioms RectangularH3.DotFBWeighted.digit_decode
#print axioms RectangularH3.DotFBWeighted.decode_bytes
#print axioms RectangularH3.DotFBWeighted.flat_index
#print axioms RectangularH3.DotFBWeighted.decode_bits
