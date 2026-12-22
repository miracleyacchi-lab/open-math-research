import Band91InitialThreeState1818
import Band91PhysicalDonorArms1818
import Band91Lag0Support1818
import BandConormalTransport

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

abbrev Band91Coeff1858 := Fin 91 → Fin 35 → ZMod 1009

def band91BlockVector1858 (z : Band91Coeff1858) (b : Fin 4) : Band91Coeff1858 :=
  fun k => if k.val / 24 = b.val then z k else 0

/-- The exact coefficient equations of the common pair frame. Both the
initial arms and all donor arms are equations of the same literal tensor. -/
def Band91CoeffSystem1858 (z : Band91Coeff1858) : Prop :=
  (∀ k : Fin 91, (band91ArmMatrix1818 (Fin.castLE (by decide : 91 ≤ 134) k)).mulVec (z k) = 0) ∧
  (∀ w : Fin 42, (band91ArmMatrix1818 (band91WinDonor1818 w)).mulVec
    (fun v => ∑ k : Fin 91, raw91seed1.coordZ (band91WinDonor1818 w) k * z k v) = 0)

attribute [local irreducible] band91ArmMatrix1818

theorem band91_actual_coeff_system1858
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0) :
    ∃ z : Band91Coeff1858, Band91CoeffSystem1858 z ∧
      ∀ i j k, u (i,j,k) = ∑ v : Fin 35, (pairNat1818 i j v : ZMod 1009) * z k v := by
  obtain ⟨z,hz⟩ := band91_pair_slice_read1818 u h
  exact ⟨z,⟨fun k => band91_actual_slice_arms1818 u h k (z k) (fun i j => hz i j k),
    fun w => band91_actual_donor_arms1818 u h z hz (band91WinDonor1818 w)⟩,hz⟩

/-- Restriction to one real support block respects every exact coefficient
constraint. The zeroed coordinates are not a new numerical witness. -/
theorem band91_block_coeff_system1858 (z : Band91Coeff1858)
    (h : Band91CoeffSystem1858 z) (b : Fin 4) :
    Band91CoeffSystem1858 (band91BlockVector1858 z b) := by
  refine ⟨?_,?_⟩
  · intro k
    by_cases hk : k.val / 24 = b.val
    · simpa only [band91BlockVector1858,hk,if_true] using h.1 k
    · simp only [band91BlockVector1858,hk,if_false,Matrix.mulVec_zero]
  · intro w
    by_cases hw : w.val / 11 = b.val
    · have he : (fun v : Fin 35 => ∑ k : Fin 91,
          raw91seed1.coordZ (band91WinDonor1818 w) k * band91BlockVector1858 z b k v) =
          (fun v => ∑ k : Fin 91, raw91seed1.coordZ (band91WinDonor1818 w) k * z k v) := by
        funext v
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k.val / 24 = b.val
        · simp only [band91BlockVector1858,hk,if_true]
        · have hne : k.val / 24 ≠ w.val / 11 := by simpa only [hw] using hk
          rw [band91_lag0_coordZ_cross_block_zero1818 w k hne,zero_mul,zero_mul]
      rw [he]
      exact h.2 w
    · have he : (fun v : Fin 35 => ∑ k : Fin 91,
          raw91seed1.coordZ (band91WinDonor1818 w) k * band91BlockVector1858 z b k v) = 0 := by
        funext v
        simp only [Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : k.val / 24 = b.val
        · have hne : k.val / 24 ≠ w.val / 11 := by omega
          rw [band91_lag0_coordZ_cross_block_zero1818 w k hne,zero_mul]
        · simp only [band91BlockVector1858,hk,if_false,Pi.zero_apply,mul_zero]
      rw [he,Matrix.mulVec_zero]

/-- Final actual consumer. A block proof is a proof of the zero coefficients
of the restricted system for every solution, not merely a numerical rank.
The existing literal modular-to-complex bridge supplies the bounded grid. -/
theorem band91_grid_of_four_coeff_blocks1858
    (hblock : ∀ (b : Fin 4) (z : Band91Coeff1858), Band91CoeffSystem1858 z →
      (∀ k : Fin 91, k.val / 24 ≠ b.val → z k = 0) →
      ∀ k : Fin 91, k.val / 24 = b.val → z k = 0) :
    GridSpan 13 13 91 134 := by
  apply grid_of_mod_literal_zero_conormal raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ
  intro u v huv
  have hz0 : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec (u-v) = 0 := by
    rw [Matrix.mulVec_sub,huv,sub_self]
  obtain ⟨z,hz,hraw⟩ := band91_actual_coeff_system1858 (u-v) hz0
  have hall : ∀ k : Fin 91, z k = 0 := by
    intro k
    let b : Fin 4 := ⟨k.val / 24,by have := k.isLt; omega⟩
    have hh := hblock b (band91BlockVector1858 z b) (band91_block_coeff_system1858 z hz b)
      (fun i hi => by simp only [band91BlockVector1858,hi,if_false]) k rfl
    simpa only [band91BlockVector1858,show k.val/24 = b.val from rfl,if_true] using hh
  apply sub_eq_zero.mp
  funext p
  rcases p with ⟨i,j,k⟩
  exact (hraw i j k).trans (by rw [hall k]; simp)

#print axioms band91_actual_coeff_system1858
#print axioms band91_block_coeff_system1858
#print axioms band91_grid_of_four_coeff_blocks1858
end RectangularH3.LowDeficit.BAND
