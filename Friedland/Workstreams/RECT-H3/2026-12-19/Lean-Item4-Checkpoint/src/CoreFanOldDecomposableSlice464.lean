import CoreFanActualDecomposableWitness460

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap

/-- In every original third coordinate, the literal row-space lift
gives the corresponding sum of the true pair contributions after
quotienting only the original marked radials. -/
theorem actual_old_decomposable_slice464 {a b c r : ℕ}
    (u : Arm293 a b c r → ℂ) (v : Arm293 a b c r → ℂ)
    (w : Fin a × Fin b → ℂ) (t : Fin c → ℂ)
    (hv : (literalJac293 (literalMarkOf294 u)).transpose *ᵥ v =
      fun q => w q.1 * t q.2) (j : Fin c) :
    let R := rawRadialSpan313 u
    let m := literalMarkOf294 u
    let vpair := fun (i : Fin r) (k : PairArm300 a b) =>
      v (i,Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl k)) k)
    t j • R.mkQ w =
      ∑ i, m.z i j • R.mkQ (literalPairMatrix362 m i *ᵥ vpair i) := by
  dsimp only
  let R := rawRadialSpan313 u
  let m := literalMarkOf294 u
  let p := fun (i : Fin r) (k : PairArm300 a b) =>
    v (i,Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl k)) k)
  have he : t j • w =
      (∑ i, m.z i j • (literalPairMatrix362 m i *ᵥ p i)) +
        (∑ i, v (i,.inr (.inr j)) • literalRadial302 u i) := by
    funext q
    have hh := congrFun hv (q,j)
    rw [literalJac_apply293] at hh
    change _ = w q * t j at hh
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply,
      literal_pair_read362,literalRadial302]
    rw [← Finset.sum_add_distrib]
    refine (mul_comm _ _).trans (hh.symm.trans ?_)
    apply Finset.sum_congr rfl
    intro i _
    simp only [p,Sum.elim_inl,Sum.elim_inr,m]
    ring
  change t j • R.mkQ w = ∑ i, m.z i j • R.mkQ (literalPairMatrix362 m i *ᵥ p i)
  have hrad (i : Fin r) : R.mkQ (literalRadial302 u i) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact Submodule.subset_span ⟨i,rfl⟩
  have h := congrArg R.mkQ he
  simpa only [map_smul,map_add,map_sum,hrad,smul_zero,Finset.sum_const_zero,add_zero] using h

#print axioms actual_old_decomposable_slice464
end RectangularH3.FortyEight.SmallWide
