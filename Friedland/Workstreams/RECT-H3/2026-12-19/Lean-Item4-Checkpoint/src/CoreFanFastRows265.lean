import CorePackedRows233
import CoreFanRadixDot264

/-! Wide words are independently read back from the exact same
row-coded modular matrix. Each inverse-product entry can then use a
single literal natural multiplication and two remainders. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix RectangularH3.SmallWide.Split188
open scoped BigOperators

def fanSpacedBase265 : ℕ := 1099511627776

def fanSpacedDot265 (n : ℕ) (rs ss : List ℕ) (i j : ℕ) : ℕ :=
  (((rs.getD i 0 * ss.getD j 0) / fanSpacedBase265^(n-1)) % fanSpacedBase265) % 1009

theorem fan_spaced_dot_eq265 {n : ℕ} (hn : n ≤ 319)
    (A B : CorePackedRows233) (rs ss : List ℕ) (i j : ℕ)
    (hr : rs.getD i 0 = fanRadixWord264 fanSpacedBase265 (fun z : Fin n => A.digit i z.val))
    (hs : ss.getD j 0 = fanRadixWord264 fanSpacedBase265
      (fun z : Fin n => B.digit j z.rev.val)) :
    fanSpacedDot265 n rs ss i j = corePackedRowsDot233 n A B i j := by
  have hb : 0 < fanSpacedBase265 := by decide
  have hcap : n*n*1023*1023 < fanSpacedBase265 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn hn) (Nat.le_refl 1023)) (Nat.le_refl 1023)
    exact h.trans_lt (by decide)
  have ha (P : CorePackedRows233) (i : ℕ) (z : Fin n) : P.digit i z.val ≤ 1023 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [fanSpacedDot265,hr,hs,fan_radix_dot264 hb hcap _ _ (ha A i) (ha B j)]
  rw [corePackedRowsDot233,dotNat_eq_sum]

theorem core_fast_rows_inj265 {I N : Type*} [Fintype N] {m : ℕ} (hm : m≤319)
    (A : Matrix I N (ZMod 1009)) (pick : Fin m → I) (col : Fin m ≃ N)
    (Pcol B : CorePackedRows233) (inverseWords pivotWords : List ℕ)
    (readback : A.submatrix pick col = Pcol.matrixᵀ)
    (hInv : ∀ i : Fin m, inverseWords.getD i.val 0 =
      fanRadixWord264 fanSpacedBase265 (fun j : Fin m => B.digit i.val j.val))
    (hPiv : ∀ j : Fin m, pivotWords.getD j.val 0 =
      fanRadixWord264 fanSpacedBase265 (fun i : Fin m => Pcol.digit j.val i.rev.val))
    (verify : ∀ i j : Fin m, fanSpacedDot265 m inverseWords pivotWords i.val j.val =
      if i=j then 1 else 0) : Function.Injective A.mulVec := by
  apply core_packed_rows_inj233 A pick col Pcol B readback
  intro i j
  rw [← fan_spaced_dot_eq265 hm B Pcol inverseWords pivotWords i.val j.val (hInv i) (hPiv j)]
  exact verify i j

#print axioms core_fast_rows_inj265
end RectangularH3.FortyEight.SmallWide
