import RectRows
import NumericSound

namespace Friedland.Word.Numeric
open Matrix Multiplication Sparse
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200
def rectangle (m n:ℕ) (a:Array ℕ) : Matrix (Fin m) (Fin n) F :=
  fun i j => (entry (a[i.val]?.getD 0) j.val : F)

theorem target_pack (r k w:ℕ) :
    targetBits r k w=pack w (fun j => entry r (k+j.val)) := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih =>
    rw [targetBits,pack,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,B]
    have he:(fun j:Fin w => entry r (k+1+j.val))=(fun j:Fin w => entry r (k+(j.val+1))):=by
      funext j
      congr 1
      omega
    rw [he]

theorem target_neg (u w:ℕ) (y:Array ℕ) (i:Fin u) :
    bits (fun j => -(-rectangle u w y) i j)=targetBits (y[i.val]?.getD 0) 0 w := by
  rw [target_pack]
  simp only [bits,Matrix.neg_apply,neg_neg,Nat.zero_add]
  apply congrArg (pack w)
  funext j
  rw [rectangle,ZMod.val_natCast]
  exact Nat.mod_mod _ _

theorem rectangular_rows (u v w:ℕ) (a x y:Array ℕ) (hn:v≤262144)
    (hv:productCheck u v w a x y=true) :
    Matches (rectangle u v a) (fun k => x[k.val]?.getD 0)
      (-rectangle u w y) (fun _ => Finset.univ) := by
  intro i
  refine ⟨by simpa using hn,fun k hk => (hk (Finset.mem_univ _)).elim,?_⟩
  have ht:=product_at u v w a x y hv i
  unfold productRow at ht
  have h:=eq_of_beq ht
  have he (k:Fin v):((rectangle u v a) i k).val=entry (a[i.val]?.getD 0) k.val:=by
    rw [rectangle,ZMod.val_natCast]
    exact Nat.mod_mod _ _
  simp only [mixRow,target_neg,he]
  simp only [dot_sum,atRow,repeated] at h
  exact h

theorem rectangular_product (u v w:ℕ) (a x y:Array ℕ) (hn:v≤262144)
    (hv:productCheck u v w a x y=true) :
    rectangle u v a * decode w (fun k:Fin v => x[k.val]?.getD 0) = -rectangle u w y :=
  sound_rows _ _ _ _ (rectangular_rows u v w a x y hn hv)
#print axioms target_neg
#print axioms rectangular_rows
#print axioms rectangular_product
end
end Friedland.Word.Numeric
