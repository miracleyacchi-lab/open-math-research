import D8GaleRawData1353
import PackedMatMul1312
import G29KrylovPackedPolynomial

namespace RectangularH3.Case3aD8Gale
set_option maxRecDepth 30000
open scoped BigOperators
open RectangularH3.Packet.G29Packed

def pairBase : Nat := 2^40
def xn (t : Fin 437) (i : Fin 13) := (x t i).toNat
def yn (t : Fin 437) (j : Fin 38) := (y t j).toNat
def PN (t : Fin 437) (k : Fin (13*38)) :=
  xn t (finProdFinEquiv.symm k).1 * yn t (finProdFinEquiv.symm k).2

def xword (t : Fin 437) := ∑ i : Fin 13, xn t i * pairBase^(i.val*38)
def yword (t : Fin 437) := ∑ j : Fin 38, yn t j * pairBase^j.val

theorem physical_pair_word1422 (t : Fin 437) :
    pack pairBase (List.ofFn (PN t)) = xword t * yword t := by
  have h (i : Fin 13) (j : Fin 38) :
      PN t (finProdFinEquiv (i,j)) * pairBase^(finProdFinEquiv (i,j)).val =
        (xn t i * pairBase^(i.val*38)) * (yn t j * pairBase^j.val) := by
    unfold PN
    rw [Equiv.symm_apply_apply]
    change xn t i * yn t j * pairBase^(j.val+38*i.val) = _
    rw [pow_add]
    rw [Nat.mul_comm 38 i.val]
    ac_rfl
  have hs : (∑ i : Fin 13, ∑ j : Fin 38, PN t (finProdFinEquiv (i,j)) *
        pairBase^(finProdFinEquiv (i,j)).val) =
      ∑ i : Fin 13, ∑ j : Fin 38, (xn t i * pairBase^(i.val*38)) * (yn t j * pairBase^j.val) :=
    congrArg (fun f : Fin 13 → Nat => ∑ i, f i)
      (funext fun i => congrArg (fun f : Fin 38 → Nat => ∑ j, f j) (funext (h i)))
  calc
    _ = (∑ k : Fin (13*38), PN t k * pairBase^k.val) :=
      RectangularH3.Krylov.pack_ofFn_power_sum _ _
    _ = (∑ i : Fin 13, ∑ j : Fin 38, PN t (finProdFinEquiv (i,j)) *
        pairBase^(finProdFinEquiv (i,j)).val) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    _ = _ := hs
    _ = xword t * yword t := by
      unfold xword yword
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem PN_read1422 (t : Fin 437) (i : Fin 13) (j : Fin 38) :
    (PN t (finProdFinEquiv (i,j)) : ZMod 1009) =
      (x t i : ZMod 1009) * (y t j : ZMod 1009) := by
  simp only [PN, Equiv.symm_apply_apply, xn, yn, x, y, Int.ofNat_eq_natCast, Int.toNat_natCast, Nat.cast_mul, Int.cast_natCast]

theorem physical_pair_row1422
    (l : Fin 437 → Nat) (r q : Fin (13*38) → Nat)
    (hl : ∀ t, l t < 1009)
    (hr : ∀ k, r k < 1009) (hq : ∀ k, r k + 1009*q k < pairBase)
    (hc : (∑ t, l t * (xword t * yword t)) =
      pack pairBase (List.ofFn r) + 1009 * pack pairBase (List.ofFn q)) :
    ∀ k, (∑ t, (l t : ZMod 1009) * (PN t k : ZMod 1009)) = (r k : ZMod 1009) := by
  intro k
  apply zmod_product_row_of_exact_pack (by decide : 0 < pairBase) l PN r q _ hr hq _ k
  · intro j
    have hx : ∀ t k, PN t k < 1024*1024 := by
      intro t k
      have h1 : xn t (finProdFinEquiv.symm k).1 < 1024 := by unfold xn x; exact Nat.mod_lt _ (by decide)
      have h2 : yn t (finProdFinEquiv.symm k).2 < 1024 := by unfold yn y; exact Nat.mod_lt _ (by decide)
      unfold PN
      have hh := Nat.mul_le_mul (show xn t (finProdFinEquiv.symm k).1 ≤ 1023 by omega)
        (show yn t (finProdFinEquiv.symm k).2 ≤ 1023 by omega)
      exact lt_of_le_of_lt hh (by decide)
    have hs : (∑ t, l t * PN t j) ≤ ∑ _ : Fin 437, 1008*(1024*1024) := by
      apply Finset.sum_le_sum
      intro t _
      exact Nat.mul_le_mul (by have := hl t; omega) (hx t j).le
    apply lt_of_le_of_lt hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    decide
  · simpa only [physical_pair_word1422] using hc

#print axioms physical_pair_word1422
#print axioms physical_pair_row1422
end RectangularH3.Case3aD8Gale
