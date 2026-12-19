import CoreFanContactTensor286

/-! Propagate the no-outside-correction statement through both velocity
projections. The projected second marks are tested in the quotient by
the actual velocity space and the radial line. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct BigOperators

theorem fan_selected_actual_velocity_zero360
    {K V W I : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (x u : I → V) (y v : I → W) (weights : I → K)
    (px : I → Module.Dual K V) (py : I → Module.Dual K W)
    (hpx : ∀ i j, px i (x j)=if i=j then 1 else 0)
    (hpy : ∀ i j, py i (y j)=if i=j then 1 else 0)
    (gx : I → Module.Dual K V) (gy : I → Module.Dual K W)
    (hgx : ∀ i, gx i (x i)=1 ∧ gx i (u i)=0)
    (hgy : ∀ i, gy i (y i)=1 ∧ gy i (v i)=0)
    (test : ∀ (i j : I), j≠i → Module.Dual K W)
    (hTest : ∀ i j h k, test i j h (y k)=if j=k then 1 else 0)
    (hVel : ∀ i j h, test i j h (v i)=0)
    (hRelation : (∑ j, (u j ⊗ₜ[K] y j + x j ⊗ₜ[K] v j)) =
      ∑ j, weights j • (x j ⊗ₜ[K] y j)) :
    (∀ i, u i=0) ∧ (∀ i, v i=0) := by
  have hyZero (i : I) : v i=0 := by
    let P : V ⊗[K] W →ₗ[K] W :=
      (TensorProduct.lid K W).toLinearMap.comp (TensorProduct.map (px i) LinearMap.id)
    have hP (a : V) (b : W) : P (a ⊗ₜ[K] b) = px i a • b := by simp [P]
    have hp := congrArg P hRelation
    simp only [map_sum,map_add,map_smul,hP,hpx] at hp
    have hv : (∑ j, px i (u j) • y j) + v i=weights i • y i := by
      simpa [Finset.sum_add_distrib,ite_smul,smul_ite,eq_comm] using hp
    let c (j : I) : K := (if i=j then weights i else 0)-px i (u j)
    have hcoef : v i=∑ j, c j • y j := by
      simp [c, sub_smul, Finset.sum_sub_distrib,ite_smul]
      exact eq_sub_of_add_eq (by simpa [add_comm] using hv)
    have hOff (j : I) (hj : j≠i) : c j=0 := by
      have he := congrArg (test i j hj) hcoef
      simpa [map_sum,map_smul,hVel,hTest,smul_eq_mul,mul_ite,eq_comm] using he.symm
    have hsingle : (∑ j, c j • y j)=c i • y i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [hOff j hj,zero_smul]
      · simp
    rw [hsingle] at hcoef
    have hz := congrArg (gy i) hcoef
    have hi : c i=0 := by simpa [map_smul,(hgy i).1,(hgy i).2] using hz.symm
    rw [hcoef,hi,zero_smul]
  refine ⟨?_,hyZero⟩
  intro i
  let P : V ⊗[K] W →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id (py i))
  have hP (a : V) (b : W) : P (a ⊗ₜ[K] b) = py i b • a := by simp [P]
  have hp := congrArg P hRelation
  have hu : u i=weights i • x i := by
    simpa [map_sum,map_add,map_smul,hP,hpy,hyZero,ite_smul,smul_ite,eq_comm] using hp
  have hz := congrArg (gx i) hu
  have hi : weights i=0 := by simpa [map_smul,(hgx i).1,(hgx i).2] using hz.symm
  rw [hu,hi,zero_smul]

#print axioms fan_selected_actual_velocity_zero360
end RectangularH3.FortyEight.SmallWide
