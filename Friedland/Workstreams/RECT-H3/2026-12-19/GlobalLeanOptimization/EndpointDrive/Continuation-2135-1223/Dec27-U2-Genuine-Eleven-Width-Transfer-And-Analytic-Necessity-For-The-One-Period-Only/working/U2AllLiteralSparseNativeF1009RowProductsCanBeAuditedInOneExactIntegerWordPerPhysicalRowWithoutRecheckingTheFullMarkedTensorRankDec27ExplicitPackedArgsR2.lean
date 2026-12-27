import PackedMatMul1312
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
open RectangularH3.Packet.G29Packed Matrix
open scoped BigOperators
def digit10 (t j:Nat):Nat:=(t/1024^j)%1024
def res10 (t j:Nat):Nat:=digit10 t j%1009
def quotient22 (t j:Nat):Nat:=(t/4194304^j)%4194304
def dotCompressed (w:Array Nat) : Nat→Nat→Nat→Nat
 | 0,_,_=>0
 | n+1,s,l=>((l%1024)%1009)*w[s]!+dotCompressed w n (s+1) (l/1024)
def nativeMatrix (m n:Nat)(a:Array Nat):Matrix (Fin m) (Fin n) (ZMod 1009):=
 Matrix.of fun i j=>(res10 a[i.val]! j.val:ZMod 1009)
theorem the_native_row_word_dot_is_precisely_the_unpacked_Fin_sum_before_any_field_reduction_dec27
 (w:Array Nat)(n s l:Nat):
 dotCompressed w n s l=∑j:Fin n,res10 l j.val*w[s+j.val]!:=by
 induction n generalizing s l with
 | zero=>simp [dotCompressed]
 | succ n ih=>
  rw [dotCompressed,ih,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  rw [show res10 l 0=(l%1024)%1009 by simp [res10,digit10]]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have eq:res10 (l/1024) j.val=res10 l (j.val+1):=by
   unfold res10 digit10
   rw [Nat.div_div_eq_div_mul,pow_succ']
  rw [eq,show s+1+j.val=s+(j.val+1) by omega]
/-- Complete check on all output coordinates of an arbitrary literal native
physical product, without reducing every native matrix sum in the kernel.
Only exact Nat word equations, canonical digit bounds and the referenced
integer-no-carry theorem are used. -/
theorem exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27
 {m n k:Nat}(hk:k≤4096)(L A C Q W:Array Nat)
 (words:∀i:Fin k,pack 4294967296 (List.ofFn (fun j:Fin n=>res10 A[i.val]! j.val))=W[i.val]!)
 (rows:∀i:Fin m,dotCompressed W k 0 L[i.val]! =
   pack 4294967296 (List.ofFn (fun t:Fin n=>res10 C[i.val]! t.val))+
   1009*pack 4294967296 (List.ofFn (fun t:Fin n=>quotient22 Q[i.val]! t.val))):
 nativeMatrix m k L * nativeMatrix k n A=nativeMatrix m n C:=by
 ext i j
 rw [Matrix.mul_apply]
 have h' (i:Fin m): (∑v:Fin k,res10 L[i.val]! v.val*W[v.val]!)=
   pack 4294967296 (List.ofFn (fun t:Fin n=>res10 C[i.val]! t.val))+
   1009*pack 4294967296 (List.ofFn (fun t:Fin n=>quotient22 Q[i.val]! t.val)):=by
  simpa only [the_native_row_word_dot_is_precisely_the_unpacked_Fin_sum_before_any_field_reduction_dec27,Nat.zero_add] using rows i
 have comp:=zmod_matmul_of_exact_packed_rows1312 (B:=4294967296) (p:=1009) (by decide)
   (fun (i:Fin m)(v:Fin k)=>res10 L[i.val]! v.val)
   (fun (v:Fin k)(t:Fin n)=>res10 A[v.val]! t.val)
   (fun (i:Fin m)(t:Fin n)=>res10 C[i.val]! t.val)
   (fun (i:Fin m)(t:Fin n)=>quotient22 Q[i.val]! t.val)
   (fun v=>W[v.val]!) words
   (by intro u t;calc
        _≤∑_v:Fin k,(1008*1008:Nat):=Finset.sum_le_sum (fun v _=>Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))))
        _<4294967296:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul];omega)
   (by intro u t;exact Nat.mod_lt _ (by decide))
   (by intro u t
       have hC:res10 C[u.val]! t.val<1009:=Nat.mod_lt _ (by decide)
       have hQ:quotient22 Q[u.val]! t.val<4194304:=Nat.mod_lt _ (by decide)
       omega) h' i j
 exact comp
end RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
