import SmallWideCoreIndexJets156
import SmallWideCoreGraphDominance155
import SmallWideCoreFactorCurve153

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

abbrev PairIndex156 (n : G → ℕ) (p : ℕ) := Fin p × Col149 n

def flatCore156 (K : CoreArray154 n q p) : Matrix (Out149 q) (PairIndex156 n p) ℂ :=
  Matrix.of fun d ij => K ij.1 ij.2 d

def seedCore156 (D : Blocks149 n q R p) : CoreArray154 n q p := D.globalF

theorem core_native_literal156 (D : Blocks149 n q R p)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (Q : coreVelocities154 D) :
    ∃ (x : Label149 R → Fin p → ℂ) (y : Label149 R → Col149 n → ℂ)
      (W : Matrix (Out149 q) (PairIndex156 n p) P153),
      atZero153 W = flatCore156 (seedCore156 D) ∧
      jet153 W = flatCore156 Q.val ∧
      W * radialCurve153 D.x x D.globalY y = 0 ∧
      (∀ᶠ t : ℂ in 𝓝 0,
        Function.Surjective (at153 t W).mulVec ∧
        Function.Surjective (at153 t (radialCurve153 D.x x D.globalY y))ᵀ.mulVec) := by
  classical
  obtain ⟨u,v,hQ⟩ := Q.property
  let B := radialCurve153 D.x u D.globalY v
  let F := flatCore156 (seedCore156 D)
  let V := flatCore156 Q.val
  have hBA (ij : PairIndex156 n p) (l : Label149 R) :
      atZero153 B ij l = literalRadial149 D l ij.1 ij.2 :=
    radialCurve_atZero153 D.x u D.globalY v ij l
  have hD (ij : PairIndex156 n p) (l : Label149 R) :
      jet153 B ij l = u l ij.1 * D.globalY l ij.2 + D.x l ij.1 * v l ij.2 :=
    radialCurve_jet153 D.x u D.globalY v ij l
  have hBLI : LinearIndependent ℂ (atZero153 B)ᵀ.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw l
    apply Fintype.linearIndependent_iff.mp hRad w _ l
    funext i j
    have he := congrFun hw (i,j)
    simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row,Matrix.transpose_apply,hBA,Pi.zero_apply] using he
  have hBinj : Function.Injective (atZero153 B).mulVec := by
    exact Matrix.mulVec_injective_iff.mpr hBLI
  obtain ⟨j,hj⟩ := (atZero153 B).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hBinj)
  let J := LinearMap.toMatrix' j
  have hJ : J * atZero153 B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show Matrix.toLin' J = j from LinearMap.toMatrix'.symm_apply_apply j]
    exact hj
  have hFB : F * atZero153 B = 0 := by
    ext d l
    have he : coreQuotient152 D (literalRadial149 D l) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hKer]
      exact Submodule.subset_span (Set.mem_range_self l)
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hBA,F,flatCore156,seedCore156,Matrix.of_apply,Matrix.zero_apply]
    simpa only [coreQuotient152,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,mul_comm] using congrFun he d
  have hVB : V * atZero153 B + F * jet153 B = 0 := by
    ext d l
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, hBA,hD,
      F,V,flatCore156,seedCore156,Matrix.of_apply,Matrix.zero_apply]
    have he := hQ l d
    rw [show (∑ i, ∑ j, Q.val i j d * literalRadial149 D l i j) =
      ∑ i, ∑ j, literalRadial149 D l i j * Q.val i j d by simp [mul_comm], he]
    rw [neg_add_eq_zero]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i : Fin p => fun j : Col149 n => D.globalF i j d * (D.x l i * v l j))]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring
  obtain ⟨W,hW,hB,hW'⟩ := core_polynomial_jet156 B J F V hJ hFB hVB
  have hFS : Function.Surjective F.mulVec := by
    intro z
    obtain ⟨t,ht⟩ := hSurj z
    refine ⟨fun ij => t ij.1 ij.2, ?_⟩
    funext d
    simpa only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,F,flatCore156,seedCore156,
      Matrix.of_apply,mul_comm,coreQuotient152,LinearMap.coe_mk,AddHom.coe_mk] using congrFun ht d
  have hBT : Function.Surjective (atZero153 Bᵀ).mulVec := by
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨Jᵀ,?_⟩
    simpa only [atZero153,Matrix.transpose_map,Matrix.transpose_mul,Matrix.transpose_one]
      using congrArg Matrix.transpose hJ
  refine ⟨u,v,W,hW,hW',hB,?_⟩
  exact (surjective_near156 W (hW.symm ▸ hFS)).and (surjective_near156 Bᵀ hBT)

#print axioms core_native_literal156
end
end RectangularH3.FortyEight.SmallWide
