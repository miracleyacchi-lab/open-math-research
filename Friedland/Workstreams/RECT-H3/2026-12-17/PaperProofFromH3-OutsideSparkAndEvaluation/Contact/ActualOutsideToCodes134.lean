import ActualOutsideCost134
import FortyEightBlockRank

/-! Bridge the exact actual incidence to the existing column-code
evaluation bound. The supplied column forms need only annihilate the
same actual contact preimage, not an independently chosen quotient. -/
namespace RectangularH3.FortyEight.Mixed
open Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c N ρ : ℕ}

theorem actual_incidence_evaluations134 (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (out : Fin N ↪ Fin r)
    (C : Matrix (Fin N) (Fin ρ) ℂ)
    {E : Fin b → Type*} [∀ j, Fintype (E j)] (f : ∀ j, E j → Dual ℂ (Fin a → ℂ))
    (h : ∀ j l, ∀ v ∈ actualContactPreimage133 z T, f j l (v j) = 0) :
    colRank (fun j => span ℂ (Set.range (fun l : E j => fun i => f j l (xAt z (out i)))))
      (LinearMap.range C.mulVecLin) ≤ (finrank ℂ (outsideIncidence134 z T out C) : ℝ) := by
  classical
  let S := actualContactPreimage133 z T
  let Y := outsideIncidence134 z T out C
  let U (j : Fin b) := (E j × Fin ρ → ℂ)
  have hφ (j : Fin b) (l : E j) :
      S ≤ LinearMap.ker ((f j l).comp (LinearMap.proj j)) :=
    fun v hv => LinearMap.mem_ker.mpr (h j l v hv)
  let φ (j : Fin b) (l : E j) :=
    S.liftQ ((f j l).comp (LinearMap.proj j)) (hφ j l)
  let L : (Fin ρ → PairSpace a b ⧸ S) →ₗ[ℂ] ∀ j, U j := LinearMap.pi fun j =>
    LinearMap.pi fun k : E j × Fin ρ => (φ j k.1).comp (LinearMap.proj k.2)
  let row (j : Fin b) (i : Fin N) : U j := fun k => f j k.1 (xAt z (out i)) * C i k.2
  have hrow (j : Fin b) (i : Fin N) : Pi.single j (row j i) ∈ Y.map L := by
    apply Submodule.mem_map.mpr
    refine ⟨_,Submodule.subset_span ⟨(i,j), rfl⟩,?_⟩
    funext u
    by_cases hu : u = j
    · subst u
      rw [Pi.single_eq_same]
      funext k
      change φ j k.1 (C i k.2 • S.mkQ (Pi.single j (xAt z (out i)))) = _
      rw [map_smul]
      change C i k.2 * f j k.1 ((Pi.single j (xAt z (out i)) : PairSpace a b) j) = _
      rw [Pi.single_eq_same, mul_comm]
    · rw [Pi.single_eq_of_ne hu]
      funext k
      change φ u k.1 (C i k.2 • S.mkQ (Pi.single j (xAt z (out i)))) = _
      rw [map_smul]
      change C i k.2 * f u k.1 ((Pi.single j (xAt z (out i)) : PairSpace a b) u) = 0
      rw [Pi.single_eq_of_ne hu,map_zero,mul_zero]
  unfold colRank
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  apply le_trans _ (disjoint_blocks_le Y L row hrow)
  exact Finset.sum_le_sum fun j _ => (code_product_rank C (fun l : E j => fun i => f j l (xAt z (out i)))).le

#print axioms actual_incidence_evaluations134
end
end RectangularH3.FortyEight.Mixed
