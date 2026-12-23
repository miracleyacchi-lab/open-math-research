import Packed5WideCore
namespace RectangularH3.ShortPaper1520
open Packed5

def radix : Nat := 1048576

def wordDigit (w j : Nat) : Nat := w / radix^j % radix

theorem digit_next (w j : Nat) : wordDigit w (j+1)=wordDigit (w/radix) j := by
  unfold wordDigit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (radix^j) radix]

theorem pack_decode {n w : Nat} (h : w<radix^n) :
    pack radix n (wordDigit w)=w := by
  induction n generalizing w with
  | zero =>
    have : w=0 := by simpa using h
    simpa [pack] using this.symm
  | succ n ih =>
    have hd : w/radix<radix^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<radix)).mpr
      simpa [Nat.pow_succ] using h
    rw [pack,show (fun j=>wordDigit w (j+1))=wordDigit (w/radix) by
      funext j;exact digit_next w j,ih hd]
    simpa [wordDigit] using Nat.mod_add_div w radix

theorem digit_pack {n : Nat} {f : Nat→Nat} (hf : ∀ j,j<n→f j<radix) :
    ∀ j,j<n→wordDigit (pack radix n f) j=f j := by
  induction n generalizing f with
  | zero => intro j hj;omega
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [wordDigit,Nat.pow_zero,Nat.div_one,pack,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf 0 (by omega))
    | succ j =>
      rw [digit_next,pack,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        Nat.div_eq_of_lt (hf 0 (by omega)),Nat.zero_add]
      exact ih (fun i hi=>hf (i+1) (by omega)) j (by omega)

/-- The literal word is bounded and has no bits outside its low slots. -/
def goodWord (n mask w : Nat) : Prop :=
  w &&& pack radix n (fun _=>mask)=w ∧ w<radix^n

instance (n mask w : Nat) : Decidable (goodWord n mask w) := by
  unfold goodWord
  infer_instance

theorem digit_and (x y j : Nat) :
    wordDigit (x &&& y) j=wordDigit x j &&& wordDigit y j := by
  unfold wordDigit
  have h : radix^j=2^(20*j) := by rw [Nat.pow_mul];rfl
  rw [h,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,←Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib]
  change ((x >>> (20*j)) &&& (y >>> (20*j))) % 2^20 =
    ((x >>> (20*j)) % 2^20) &&& ((y >>> (20*j)) % 2^20)
  rw [Nat.and_mod_two_pow]

theorem good_digit_le {n mask w j : Nat} (hm : mask<radix)
    (hw : goodWord n mask w) (hj : j<n) : wordDigit w j≤mask := by
  have he:=congrArg (fun x=>wordDigit x j) hw.1
  rw [digit_and,digit_pack (fun _ _=>hm) j hj] at he
  rw [←he]
  exact Nat.and_le_right

#print axioms pack_decode
#print axioms good_digit_le
end RectangularH3.ShortPaper1520
