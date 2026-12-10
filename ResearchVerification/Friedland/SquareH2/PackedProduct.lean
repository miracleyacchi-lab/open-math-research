import ResearchVerification.Friedland.TriangularProductCertificate
import Mathlib.Data.Nat.Digits.Lemmas

/-! A compact rowwise product checker for the actual finite satellite
minors. Evaluate a whole natural-number row as one base-B integer.
Choose B > 10000*n, so the ordinary products of the representatives
of elements of ZMod 101 never carry into another coordinate.
The modular product is then recovered by reducing each decoded digit.

The checker proves exactly the original matrix product equality, not
an approximate rank or an externally asserted determinant. This file
does not assert any untested finite certificate. -/

namespace ResearchVerification.Friedland.SquareH2.PackedProduct

open scoped BigOperators
open Matrix

/-- Strictly larger than every unreduced dot-product coordinate.
The extra 2 also makes the base valid when n=0. -/
def base (n : ℕ) : ℕ := 10000*n+2

def packNat {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : ℕ :=
  Nat.ofDigits b (List.ofFn v)

theorem pack_eq_sum {n : ℕ} (b : ℕ) (v : Fin n → ℕ) :
    packNat b v=∑ j,v j*b^j.val := by
  induction n with
  | zero => simp [packNat]
  | succ n ih =>
    change Nat.ofDigits b (List.ofFn v)=_
    rw [List.ofFn_succ,Nat.ofDigits_cons,Fin.sum_univ_succ]
    change v 0+b*packNat b (fun j : Fin n => v j.succ)=_
    rw [ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Ordinary linear combination of encoded rows, with no modular
reduction at this stage. -/
theorem pack_sum {n k : ℕ} (b : ℕ) (a : Fin k → ℕ)
    (u : Fin k → Fin n → ℕ) :
    (∑ i,a i*packNat b (u i))=
      packNat b (fun j => ∑ i,a i*u i j) := by
  calc
    _ = ∑ i : Fin k,∑ j : Fin n,(a i*u i j)*b^j.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [pack_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm,pack_eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]

theorem no_carry {n : ℕ} (L U : Matrix (Fin n) (Fin n) (ZMod 101))
    (i j : Fin n) :
    (∑ k,(L i k).val*(U k j).val)<base n := by
  have H : (∑ k : Fin n,(L i k).val*(U k j).val) ≤
      ∑ _ : Fin n,(10000:ℕ) := by
    apply Finset.sum_le_sum
    intro k _
    have hl : (L i k).val ≤ 100 := by
      have h := ZMod.val_lt (L i k)
      omega
    have hu : (U k j).val ≤ 100 := by
      have h := ZMod.val_lt (U k j)
      omega
    exact Nat.mul_le_mul hl hu
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  unfold base
  omega

/-- Decoding is exact for bounded digits even when the high digits
are zero. -/
theorem decode_pack {n : ℕ} (b : ℕ) (hb : 1<b)
    (v : Fin n → ℕ) (hv : ∀ j,v j<b) :
    Nat.digitsAppend b n (packNat b v)=List.ofFn v := by
  apply (Nat.setInvOn_digitsAppend_ofDigits hb n).1
  exact ⟨by simp,List.forall_mem_ofFn_iff.mpr hv⟩

def rowSum {n : ℕ} (L : Matrix (Fin n) (Fin n) (ZMod 101))
    (uCode : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ k,(L i k).val*uCode k

/-- Computational certificate: compare the whole decoded row against
the actual target row. The upper factor may be encoded only once. -/
def rowCheck {n : ℕ} (M L : Matrix (Fin n) (Fin n) (ZMod 101))
    (uCode : Fin n → ℕ) (i : Fin n) : Prop :=
  (Nat.digitsAppend (base n) n (rowSum L uCode i)).map (fun x => x%101)=
    List.ofFn (fun j => (M i j).val)

/-- The packed comparison implies the original entrywise equality.
The code witness is checked against the same upper factor. -/
theorem row_sound {n : ℕ} (M L U : Matrix (Fin n) (Fin n) (ZMod 101))
    (uCode : Fin n → ℕ) (hc : ∀ k,uCode k=packNat (base n) (fun j => (U k j).val))
    (i : Fin n) (hr : rowCheck M L uCode i) :
    ∀ j,M i j=(L*U) i j := by
  let v : Fin n → ℕ := fun j => ∑ k,(L i k).val*(U k j).val
  have hp : rowSum L uCode i=packNat (base n) v := by
    unfold rowSum
    simp_rw [hc]
    exact pack_sum (base n) (fun k => (L i k).val) (fun k j => (U k j).val)
  have hb : 1<base n := by unfold base; omega
  have hd : Nat.digitsAppend (base n) n (packNat (base n) v)=List.ofFn v :=
    decode_pack _ hb v (no_carry L U i)
  unfold rowCheck at hr
  rw [hp,hd,List.map_ofFn] at hr
  have hfun : (fun j : Fin n => v j%101)=(fun j => (M i j).val) :=
    List.ofFn_injective hr
  intro j
  have hval : (M i j).val=v j%101 := (congrFun hfun j).symm
  have hmod : M i j=(v j : ZMod 101) := by
    apply ZMod.val_injective 101
    rw [hval,ZMod.val_natCast]
  rw [hmod]
  change ((∑ k : Fin n,(L i k).val*(U k j).val : ℕ) : ZMod 101)=(L*U) i j
  simp only [Nat.cast_sum,Nat.cast_mul,ZMod.natCast_zmod_val,Matrix.mul_apply]

/-- Checked row codes and comparisons certify the full product,
hence the same complex unit theorem as the validated PLU pilot. -/
theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p : Fin n → Fin n) (L U : Matrix (Fin n) (Fin n) (ZMod 101))
    (uCode : Fin n → ℕ)
    (hc : ∀ k,uCode k=packNat (base n) (fun j => (U k j).val))
    (hr : ∀ i,rowCheck ((A.map (Int.castRingHom (ZMod 101))).submatrix p id) L uCode i)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (hl : ∀ i,L i i ≠ 0) (hu : ∀ i,U i i ≠ 0) :
    IsUnit (A.map (Int.castRingHom ℂ)) := by
  apply TriangularProductCertificate.complex_unit A p L U _ hL hU hl hu
  ext i j
  exact row_sound _ L U uCode hc i (hr i) j

#print axioms pack_sum
#print axioms no_carry
#print axioms row_sound
#print axioms complex_unit

end ResearchVerification.Friedland.SquareH2.PackedProduct
