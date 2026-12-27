import PackedMatMul1312
import Mathlib.Data.Matrix.Mul
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
open RectangularH3.Packet.G29Packed Matrix
open scoped BigOperators
def pureEntry10 (s:Array Nat)(i j:Nat):Nat:=(s[i]! >>> (10*j))%1024
def quotient22 (s:Array Nat)(i j:Nat):Nat:=(s[i]! >>> (22*j))%4194304
def unitDigit {n:ℕ}(i j:Fin n):ℕ:=if i=j then 1 else 0
theorem a_true_left_inverse_over_1009_from_all_packed_32bit_rows_up_to_4096_terms_dec27
 {k n:ℕ}(hk:k≤4096)(L A Q W:Array Nat)
 (rows:∀i:Fin k,pack 4294967296 (List.ofFn (fun j:Fin n=>pureEntry10 A i.val j.val))=W[i.val]!)
 (exactNat:∀i:Fin n,(∑j:Fin k,pureEntry10 L i.val j.val*W[j.val]!)=
   pack 4294967296 (List.ofFn (unitDigit i))+
    1009*pack 4294967296 (List.ofFn (fun j:Fin n=>quotient22 Q i.val j.val))):
 (Matrix.of fun (i:Fin n)(j:Fin k)=>(pureEntry10 L i.val j.val : ZMod 1009))*
 (Matrix.of fun (i:Fin k)(j:Fin n)=>(pureEntry10 A i.val j.val : ZMod 1009))=1:=by
 ext i j
 rw[Matrix.mul_apply]
 have eq:=zmod_matmul_of_exact_packed_rows1312 (B:=4294967296) (p:=1009) (by decide)
   (fun (i:Fin n)(j:Fin k)=>pureEntry10 L i.val j.val)
   (fun (i:Fin k)(j:Fin n)=>pureEntry10 A i.val j.val)
   unitDigit (fun i j=>quotient22 Q i.val j.val) (fun j=>W[j.val]!) rows
   (by
    intro u v
    calc
     _ ≤ ∑ _j:Fin k,(1023*1023:ℕ) :=Finset.sum_le_sum fun j _=>Nat.mul_le_mul
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<1024)))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<1024)))
     _ < 4294967296 :=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];omega)
   (by intro u v;unfold unitDigit;split <;> decide)
   (by intro u v;have b:quotient22 Q u.val v.val<4194304:=Nat.mod_lt _ (by decide);unfold unitDigit;split <;> omega)
   exactNat i j
 simpa [Matrix.one_apply,unitDigit] using eq
#print axioms a_true_left_inverse_over_1009_from_all_packed_32bit_rows_up_to_4096_terms_dec27
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
