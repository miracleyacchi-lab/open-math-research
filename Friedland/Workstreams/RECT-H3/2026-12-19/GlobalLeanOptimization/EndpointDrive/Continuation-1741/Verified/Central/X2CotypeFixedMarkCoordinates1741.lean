import X2CotypeFullOutOrbit1444
import X2NativeKernelFrame0203

namespace RectangularH3.X2
open Matrix
open scoped BigOperators

variable {K B T W WP WC : Type} [Field K] [Fintype W]

/-- Recover the coordinates of the actual W′ and WC columns in the same
literal basic W. No alternative complement or owner plane is chosen. -/
theorem x2_cotype_fixed_mark_coordinates1741
    (w : W → B → K) (wp : WP → B → K) (wc : WC → B → K)
    (hWP : ∀ j,wp j ∈ Submodule.span K (Set.range w))
    (hWC : ∀ j,wc j ∈ Submodule.span K (Set.range w)) :
    let WB : Matrix B W K := fun i j => w j i
    ∃ (W₁ : Matrix W WP K) (W₂ : Matrix W WC K),
      (∀ j i,wp j i = ∑ k : W, WB i k * W₁ k j) ∧
      (∀ j i,wc j i = ∑ k : W, WB i k * W₂ k j) ∧
      (∀ j,(cotypeBasicLift1444 (T:=T) WB * W₁).col j =
        nativeBasicLift0203 (E:=T) (wp j)) := by
  intro WB
  have hc (v : B → K) (hv : v ∈ Submodule.span K (Set.range w)) :
      ∃ c : W → K, ∀ i, v i = ∑ k : W, WB i k * c k := by
    have hj : v ∈ LinearMap.range (Fintype.linearCombination K w) := by
      rw [Fintype.range_linearCombination]
      exact hv
    obtain ⟨c,hc⟩ := hj
    refine ⟨c,fun i => ?_⟩
    simpa only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,WB,mul_comm] using congrFun hc.symm i
  choose cp hcp using fun j => hc (wp j) (hWP j)
  choose cc hcc using fun j => hc (wc j) (hWC j)
  let W₁ : Matrix W WP K := fun i j => cp j i
  let W₂ : Matrix W WC K := fun i j => cc j i
  refine ⟨W₁,W₂,hcp,hcc,?_⟩
  intro j
  funext i
  rcases i with i | i
  · change (∑ k : W, WB i k * W₁ k j) = wp j i
    exact (hcp j i).symm
  · change (∑ k : W, 0 * W₁ k j) = 0
    simp

#print axioms x2_cotype_fixed_mark_coordinates1741
end RectangularH3.X2
