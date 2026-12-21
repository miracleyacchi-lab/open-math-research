import D8GalePairPack1422
import D8GalePairBasis1422

namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
open RectangularH3.Packet.G29Packed

/-- The stored row coordinates are interpreted as physical A×B cell coordinates
using precisely the same cell ordering as the pair chart. -/
def nNat1422 (i : Fin 13) (j : Fin 38) (f : Fin 57) : Nat :=
  (flatN1422 (finProdFinEquiv (i,j)) f).val
def nWord1422 (i : Fin 13) (j : Fin 38) : Nat :=
  pack pairBase (List.ofFn (nNat1422 i j))

private theorem small_arm_raw1422 {m : Nat} (hm : m ≤ 38)
    (A : Fin m → Nat) (C : Fin m → Fin 57 → Nat) (f : Fin 57)
    (hA : ∀ k, A k < 1024) (hC : ∀ k, C k f < 1009) :
    (∑ k, A k * C k f) < pairBase := by
  have h : (∑ k, A k * C k f) ≤ ∑ _ : Fin m, 1023*1008 := by
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (hA k)) (Nat.le_of_lt_succ (hC k))
  apply lt_of_le_of_lt h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) (by decide)

theorem actual_xarm_word1422 (t : Fin 437) (i : Fin 13) (r q : Fin 57 → Nat)
    (hr : ∀ f, r f < 1009)
    (hq : ∀ f, r f + 1009*q f < pairBase)
    (hc : (∑ j, yn t j * nWord1422 i j) =
        pack pairBase (List.ofFn r) + 1009 * pack pairBase (List.ofFn q)) :
    ∀ f, (∑ j, (y t j : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j)) f) = (r f : ZMod 1009) := by
  have h := zmod_product_row_of_exact_pack (by decide : 0 < pairBase)
    (yn t) (nNat1422 i) r q
    (fun f => small_arm_raw1422 (by decide) (yn t) (nNat1422 i) f
      (fun j => by unfold yn y; exact Nat.mod_lt _ (by decide))
      (fun j => ZMod.val_lt _))
    hr hq hc
  simpa only [nNat1422, ZMod.natCast_zmod_val, yn, y, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast] using h

theorem actual_yarm_word1422 (t : Fin 437) (j : Fin 38) (r q : Fin 57 → Nat)
    (hr : ∀ f, r f < 1009)
    (hq : ∀ f, r f + 1009*q f < pairBase)
    (hc : (∑ i, xn t i * nWord1422 i j) =
        pack pairBase (List.ofFn r) + 1009 * pack pairBase (List.ofFn q)) :
    ∀ f, (∑ i, (x t i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j)) f) = (r f : ZMod 1009) := by
  have h := zmod_product_row_of_exact_pack (by decide : 0 < pairBase)
    (xn t) (fun i => nNat1422 i j) r q
    (fun f => small_arm_raw1422 (by decide) (xn t) (fun i => nNat1422 i j) f
      (fun i => by unfold xn x; exact Nat.mod_lt _ (by decide))
      (fun i => ZMod.val_lt _))
    hr hq hc
  simpa only [nNat1422, ZMod.natCast_zmod_val, xn, x, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast] using h

#print axioms actual_xarm_word1422
#print axioms actual_yarm_word1422
end RectangularH3.Case3aD8Gale
