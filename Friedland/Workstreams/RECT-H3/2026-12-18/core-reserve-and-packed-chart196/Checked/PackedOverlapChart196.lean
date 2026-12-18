import PairedChartDigits195

/-! Store each dense arithmetic chart as one packed Nat, not thousands
of array cells repeatedly unfolded by kernel reduction. Sixteen-bit
digits suffice for residues modulo 65521. The kernel still proves each
entry of the right inverse and normalization equations. -/
namespace RectangularH3.SmallWide.Split188
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

structure PackedOverlap196 where
  payload : ℕ
  cols : ℕ

def PackedOverlap196.digit (A : PackedOverlap196) (i j : ℕ) : ℕ :=
  (A.payload >>> (16*(A.cols*i+j))) % 65536

def PackedOverlap196.matrix {m n : ℕ} (A : PackedOverlap196) : Matrix (Fin m) (Fin n) Q :=
  fun i j => A.digit i.val j.val

def mulPackedOverlap196 (k : ℕ) (A B : PackedOverlap196) (i j : ℕ) : ℕ :=
  dotNat k (fun l => A.digit i l.val * B.digit l.val j) % 65521

theorem inversePackedOverlap196 {m : ℕ} (A I : PackedOverlap196)
    (h : ∀ i j : Fin m, mulPackedOverlap196 m A I i.val j.val = if i=j then 1 else 0) :
    (A.matrix : Matrix (Fin m) (Fin m) Q) * I.matrix = 1 := by
  ext i j
  have hh := congrArg (fun n : ℕ => (n : Q)) (h i j)
  simp only [mulPackedOverlap196,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul] at hh
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases e : i=j <;> simpa [PackedOverlap196.matrix,e] using hh

theorem normalPackedOverlap196 {m k : ℕ} (P U B : PackedOverlap196)
    (h : ∀ i : Fin m, ∀ j : Fin k,
      (mulPackedOverlap196 m P U i.val j.val+B.digit i.val j.val)%65521=0) :
    (P.matrix : Matrix (Fin m) (Fin m) Q) * (U.matrix : Matrix (Fin m) (Fin k) Q) = -B.matrix := by
  ext i j
  have hh := congrArg (fun n : ℕ => (n : Q)) (h i j)
  simp only [mulPackedOverlap196,dotNat_eq_sum,ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_add,Nat.cast_zero] at hh
  change (∑ l, (P.matrix : Matrix (Fin m) (Fin m) Q) i l * (U.matrix : Matrix (Fin m) (Fin k) Q) l j) +
    (B.matrix : Matrix (Fin m) (Fin k) Q) i j=0 at hh
  change (∑ l, (P.matrix : Matrix (Fin m) (Fin m) Q) i l * (U.matrix : Matrix (Fin m) (Fin k) Q) l j) =
    -((B.matrix : Matrix (Fin m) (Fin k) Q) i j)
  rw [←zero_sub,←hh,add_sub_cancel_right]

def normalizePackedOverlap196 {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) Q) (e : Fin n ≃ Fin m ⊕ Fin k)
    (P U B I : PackedOverlap196)
    (normal : ∀ i : Fin m, ∀ j : Fin k,
      (mulPackedOverlap196 m P U i.val j.val+B.digit i.val j.val)%65521=0)
    (inv : ∀ i j : Fin m, mulPackedOverlap196 m P I i.val j.val=if i=j then 1 else 0)
    (pivot : pivotLeft A e=P.matrix) (rest : pivotRight A e=B.matrix) :
    CheckedNormalizedChart194 A e where
  upper := U.matrix
  norm := by rw [pivot,rest]; exact normalPackedOverlap196 P U B normal
  full := by
    have h : Fact (1 < (65521 : ℕ)) := ⟨by decide⟩
    rw [pivot]
    exact det_ne_of_rightInverse (inversePackedOverlap196 P I inv)

#print axioms normalizePackedOverlap196
end RectangularH3.SmallWide.Split188
