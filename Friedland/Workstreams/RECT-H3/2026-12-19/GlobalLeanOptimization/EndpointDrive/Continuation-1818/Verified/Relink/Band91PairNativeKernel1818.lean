import Band91PairAllLiteralEq1818
import Band91PairAllNormRelations1818
import Band91PairFreeRows1818
import Band91PairAllPhysicalWords1818
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- The full normalized pair uses the same physical raw points and the
checked whole-row integer packing, not a stored matrix as a field axiom. -/
theorem pair_normalized_exact1818 (i : Fin 134) (v : Fin 169) :
    (∑ k : Fin 134, (lAllPair1818 i k : ZMod 1009) * pairRawPhysical1818 k v) =
      (targetPairNat1818 i v : ZMod 1009) := by
  have hreads (k : Fin 134) :
      pack betaPair1818 (List.ofFn (pairRawNat1818 k)) = pairLiteralWord1818 k :=
    (all_pair_words_physical1818 k).trans (pair_all_literal_eq1818 k)
  have e := zmod_matmul_of_exact_packed_rows1312 (B:=betaPair1818) (p:=1009) (by decide)
      lAllPair1818 pairRawNat1818 targetPairNat1818 qAllPair1818 pairLiteralWord1818 hreads
      (by
        intro i j
        have hx (k i) : armCoordXN1818 k i ≤ 1008 := by
          simp only [armCoordXN1818]
          split
          · decide
          · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009))
        have hy (k i) : armCoordYN1818 k i ≤ 1008 := by
          simp only [armCoordYN1818]
          split
          · decide
          · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009))
        calc
          _ ≤ ∑ _k : Fin 134, 1008 * (1008 * 1008) := by
            apply Finset.sum_le_sum
            intro k _
            exact Nat.mul_le_mul
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1009)))
              (Nat.mul_le_mul (hx _ _) (hy _ _))
          _ < betaPair1818 := by decide +kernel)
      pairTarget_bnd1818
      (by
        intro i j
        have hq : qAllPair1818 i j < 268435456 := Nat.mod_lt _ (by decide)
        have hr := pairTarget_bnd1818 i j
        change _ < 274877906944
        omega)
      pair_all_target_relations1818 i v
  simpa only [pairRawNat_cast1818] using e

def pairPhysicalMatrix1818 : Matrix (Fin 134) (Fin 169) (ZMod 1009) :=
  pairRawPhysical1818

def pairNormalizeLeft1818 : Matrix (Fin 134) (Fin 134) (ZMod 1009) :=
  fun i j => (lAllPair1818 i j : ZMod 1009)

theorem pair_matrix_mul1818 (i : Fin 134) (v : Fin 169) :
    (pairNormalizeLeft1818 * pairPhysicalMatrix1818) i v =
      (targetPairNat1818 i v : ZMod 1009) :=
  (Matrix.mul_apply (M:=pairNormalizeLeft1818) (N:=pairPhysicalMatrix1818) (i:=i) (k:=v)).trans
    (pair_normalized_exact1818 i v)

attribute [local irreducible] pairPhysicalMatrix1818 pairNormalizeLeft1818 pairRawPhysical1818
  pairNMatrix1818 lAllPair1818 targetPairNat1818 pairNormIndex1818

theorem pair_kernel_reconstruct1818 (x : Fin 169 → ZMod 1009)
    (hx : Matrix.mulVec pairPhysicalMatrix1818 x = 0) :
    pairNMatrix1818.mulVec (fun f => x (pairNormIndex1818 (.inr f))) = x := by
  have hn (i : Fin 134) (j : Fin 134 ⊕ Fin 35) :
      (pairNormalizeLeft1818 * pairPhysicalMatrix1818) i (pairNormIndex1818 j) =
        j.elim (fun q => (1 : Matrix (Fin 134) (Fin 134) (ZMod 1009)) i q)
          (fun q => -pairNMatrix1818 (pairNormIndex1818 (.inl i)) q) := by
    cases j with
    | inl j => exact (pair_matrix_mul1818 i (pairNormIndex1818 (.inl j))).trans (pair_target_pivot1818 i j)
    | inr j => exact (pair_matrix_mul1818 i (pairNormIndex1818 (.inr j))).trans (pair_target_free1818 i j)
  exact kernel_reconstruct_of_normalized_table1200 pairPhysicalMatrix1818
    pairNMatrix1818 pairNormalizeLeft1818 pairNormIndex1818 pair_free_rows1818 hn x hx

#print axioms pair_normalized_exact1818
#print axioms pair_kernel_reconstruct1818
end RectangularH3.LowDeficit.BAND
