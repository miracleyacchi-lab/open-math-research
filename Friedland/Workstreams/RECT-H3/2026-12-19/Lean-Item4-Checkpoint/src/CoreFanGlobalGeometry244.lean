import SmallWideCoreGraphSurj154
import CoreFanCommonOrdered243

/-! Use the original block vertices, not a synthetic dimension argument,
to identify the quotient map in the graph differential.  Local exact
kernel and product independence supplied by the true chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p k : ℕ}

def coreLocalQuotient244 (D : Blocks149 n q R p) (g : S) :
    LocalPair149 n p g →ₗ[ℂ] (Fin (q g) → ℂ) where
  toFun u d := ∑ i, ∑ j, u i j * D.F g i j d
  map_add' u v := by funext d; simp [add_mul,Finset.sum_add_distrib]
  map_smul' t u := by
    funext d
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem core_global_local244 (D : Blocks149 n q R p) (u : GlobalPair149 n p)
    (g : S) (d : Fin (q g)) :
    coreQuotient152 D u ⟨g,d⟩ = coreLocalQuotient244 D g (readBlock149 g u) d := by
  change (∑ i, ∑ j, u i j * D.globalF i j ⟨g,d⟩) = ∑ i, ∑ j, u i ⟨g,j⟩ * D.F g i j d
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Blocks149.globalF,Ne.symm hne]
  · simp

theorem core_global_exact244 (D : Blocks149 n q R p)
    (hInd : ∀ g, LinearIndependent ℂ (blockRadial149 D g))
    (hKer : ∀ g, LinearMap.ker (coreLocalQuotient244 D g) =
      Submodule.span ℂ (Set.range (blockRadial149 D g)))
    (hSurj : ∀ g, Function.Surjective (coreLocalQuotient244 D g)) :
    LinearIndependent ℂ (literalRadial149 D) ∧
    LinearMap.ker (coreQuotient152 D) = Submodule.span ℂ (Set.range (literalRadial149 D)) ∧
    Function.Surjective (coreQuotient152 D) := by
  obtain ⟨J,hJ,hK,hS⟩ := core_quotient_kernel149 D _ hKer
  have he : coreQuotient152 D = J := by
    apply LinearMap.ext
    intro u
    funext z
    obtain ⟨g,d⟩ := z
    rw [core_global_local244,hJ]
  exact ⟨independent_core_blocks149 D hInd,by rwa [he],by rw [he]; exact hS hSurj⟩

theorem core_global_graph244 (D : Blocks149 n q R p)
    (hInd : ∀ g, LinearIndependent ℂ (blockRadial149 D g))
    (hKer : ∀ g, LinearMap.ker (coreLocalQuotient244 D g) =
      Submodule.span ℂ (Set.range (blockRadial149 D g)))
    (hSurj : ∀ g, Function.Surjective (coreLocalQuotient244 D g))
    (hRank : ∀ g h, Function.Injective (actualCoreOrderedMatrix151 (k := k) D g h).mulVec)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ))
    (hOff : ∀ i : Fin p, k ≤ i.val → P i=0)
    (hKill : ∀ i : Fin p, i.val < k → ∀ j, P i (D.globalF i j)=0) :
    Function.Surjective (graphDifferential154 D P) := by
  obtain ⟨hI,hK,_⟩ := core_global_exact244 D hInd hKer hSurj
  apply graph_differential_surjective154 D P hOff hKill hI hK
  intro g h B hB
  have hv := ordered_mem_raw_kernel151 D g h B hB
  have hz := hRank g h (hv.trans (Matrix.mulVec_zero _).symm)
  funext l d
  exact congrFun hz (l,d)

#print axioms core_global_graph244
end
end RectangularH3.FortyEight.SmallWide
