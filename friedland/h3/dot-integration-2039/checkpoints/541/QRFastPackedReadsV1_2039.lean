import FBSpreadPackedDigitsV2
import FBPackedPhysicalProduct
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

theorem spread_read2039 {B0 B1 n raw big : Nat}
    (h0 : 0 < B0) (h01 : B0 ≤ B1) (hbig : big < B1^n)
    (eq : spreadDigits B0 B1 n raw = big) (j : Fin n) :
    radixDigit B1 big j = radixDigit B0 raw j := by
  have h1 : 0 < B1 := lt_of_lt_of_le h0 h01
  have hd0 : ∀ i : Fin n, radixDigit B0 raw i < B1 :=
    fun i => lt_of_lt_of_le (Nat.mod_lt _ h0) h01
  have hd1 : ∀ i : Fin n, radixDigit B1 big i < B1 := fun i => Nat.mod_lt _ h1
  have ep : packNat B1 (radixDigit B0 raw : Fin n → Nat) =
      packNat B1 (radixDigit B1 big : Fin n → Nat) := by
    rw [←spreadDigits_eq_pack, packNat_digits h1 _ hbig]
    exact eq
  exact congrFun (packNat_inj h1 _ _ hd1 hd0 ep.symm) j

def residueSpread2039 (B0 B1 p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => (z%B0)%p+B1*residueSpread2039 B0 B1 p n (z/B0)

theorem residueSpread_eq_pack2039 (B0 B1 p n z : Nat) :
    residueSpread2039 B0 B1 p n z =
    packNat B1 (fun i : Fin n => radixDigit B0 z i % p) := by
  induction n generalizing z with
  | zero => simp [residueSpread2039,packNat]
  | succ n ih =>
    rw [residueSpread2039,packNat_succ,ih]
    have digit_eq : (fun i : Fin n => radixDigit B0 z i.succ) =
        (radixDigit B0 (z/B0) : Fin n→Nat) := by
      funext i
      unfold radixDigit
      rw [Fin.val_succ,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm B0]
    have htail : (fun i : Fin n => radixDigit B0 z i.succ % p) =
        (fun i : Fin n => radixDigit B0 (z/B0) i % p) := by
      funext i
      rw [congrFun digit_eq i]
    rw [htail]
    simp [radixDigit]

theorem residue_read2039 {B0 B1 p n big small : Nat}
    (hp : 0 < p) (hp1 : p ≤ B1) (hsmall : small < B1^n)
    (eq : residueSpread2039 B0 B1 p n big = small) (j : Fin n) :
    radixDigit B0 big j % p = radixDigit B1 small j := by
  have h1 : 0 < B1 := lt_of_lt_of_le hp hp1
  have hd0 : ∀ i : Fin n, radixDigit B0 big i % p < B1 :=
    fun i => lt_of_lt_of_le (Nat.mod_lt _ hp) hp1
  have hd1 : ∀ i : Fin n, radixDigit B1 small i < B1 := fun i => Nat.mod_lt _ h1
  have ep : packNat B1 (fun i : Fin n => radixDigit B0 big i % p) =
      packNat B1 (radixDigit B1 small : Fin n → Nat) := by
    rw [←residueSpread_eq_pack2039, packNat_digits h1 _ hsmall]
    exact eq
  exact congrFun (packNat_inj h1 _ _ hd0 hd1 ep) j

#print axioms spread_read2039
#print axioms residueSpread_eq_pack2039
#print axioms residue_read2039
end RectangularH3.FBOriginalV24
