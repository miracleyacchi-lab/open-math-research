import CoreFanMultiPivot290
import CoreFanLinearCoreLift287
import SmallWideCoreNativeLiteral156
import ContactOpen

/-! Actual ordered rank-one products in one multivariate chart; the
same quotient has the requested first derivatives in all coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.Contact
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ} {σ : Type*} [Fintype σ]


def multiFactors291 {m r : Type*} (X : Matrix m r ℂ) (U : σ → Matrix m r ℂ) :
    Matrix m r (MultiP290 σ) := X.map C + multiLinear290 U

theorem multiFactors_zero291 {m r : Type*} (X : Matrix m r ℂ) (U : σ → Matrix m r ℂ) :
    multiZero290 (multiFactors291 X U) = X := by
  ext i j
  have hz := congrFun (congrFun (multiLinear_zero290 U) i) j
  change eval 0 (multiLinear290 U i j) = 0 at hz
  simp only [multiZero290,multiFactors291,Matrix.map_apply,Matrix.add_apply,map_add,eval_C,hz,add_zero]

theorem multiFactors_jet291 {m r : Type*} (X : Matrix m r ℂ) (U : σ → Matrix m r ℂ) (a : σ) :
    multiJet290 a (multiFactors291 X U) = U a := by
  ext i j
  have hj := congrFun (congrFun (multiLinear_jet290 U a) i) j
  change eval 0 (pderiv a (multiLinear290 U i j)) = U a i j at hj
  simp only [multiJet290,multiFactors291,Matrix.map_apply,Matrix.add_apply,map_add,pderiv_C,
    hj,zero_add]

def multiRadial291
    (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
    (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ)) :
    Matrix (PairIndex156 n p) (Label149 R) (MultiP290 σ) :=
  fun ij l => X l ij.1 * Y l ij.2

omit [Fintype G] [DecidableEq G] [Fintype σ] in
theorem multiRadial_zero291
    (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
    (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
    (ij : PairIndex156 n p) (l : Label149 R) :
    multiZero290 (multiRadial291 X Y) ij l =
      multiZero290 X l ij.1 * multiZero290 Y l ij.2 := by
  simp [multiZero290,multiRadial291]

omit [Fintype G] [DecidableEq G] [Fintype σ] in
theorem multiRadial_jet291
    (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
    (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
    (a : σ) (ij : PairIndex156 n p) (l : Label149 R) :
    multiJet290 a (multiRadial291 X Y) ij l =
      multiJet290 a X l ij.1 * multiZero290 Y l ij.2 +
      multiZero290 X l ij.1 * multiJet290 a Y l ij.2 := by
  simp [multiJet290,multiZero290,multiRadial291, mul_comm, add_comm]

theorem fan_core_literal_multichart291 (D : Blocks149 n q R p)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (Q : σ → coreVelocities154 D) :
    ∃ (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
      (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
      (J : Matrix (Label149 R) (PairIndex156 n p) ℂ)
      (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ)),
      let B := multiRadial291 X Y
      multiZero290 X = D.x ∧ multiZero290 Y = D.globalY ∧
      J * multiZero290 B = 1 ∧ multiZero290 W = flatCore156 (seedCore156 D) ∧
      W * B = 0 ∧ (∀ a, multiJet290 a W = flatCore156 (Q a).val) ∧
      Generic (fun z : σ → ℂ =>
        Function.Surjective (W.map (eval z)).mulVec ∧
        Function.Surjective (Bᵀ.map (eval z)).mulVec) := by
  classical
  obtain ⟨u,v,huv⟩ := fan_core_linear_lift287 D
  let X := multiFactors291 (σ:=σ) D.x (fun a => u (Q a))
  let Y := multiFactors291 (σ:=σ) D.globalY (fun a => v (Q a))
  let B := multiRadial291 X Y
  let F := flatCore156 (seedCore156 D)
  have hX : multiZero290 X = D.x := multiFactors_zero291 _ _
  have hY : multiZero290 Y = D.globalY := multiFactors_zero291 _ _
  have hBA (ij : PairIndex156 n p) (l : Label149 R) :
      multiZero290 B ij l = literalRadial149 D l ij.1 ij.2 := by
    rw [show B = _ from rfl, multiRadial_zero291,hX,hY,literalRadial149]
  have hD (a : σ) (ij : PairIndex156 n p) (l : Label149 R) :
      multiJet290 a B ij l =
        u (Q a) l ij.1 * D.globalY l ij.2 + D.x l ij.1 * v (Q a) l ij.2 := by
    rw [show B = _ from rfl,multiRadial_jet291,hX,hY]
    rw [show multiJet290 a X = u (Q a) from multiFactors_jet291 _ _ _,
      show multiJet290 a Y = v (Q a) from multiFactors_jet291 _ _ _]
  have hBLI : LinearIndependent ℂ (multiZero290 B)ᵀ.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw l
    apply Fintype.linearIndependent_iff.mp hRad w _ l
    funext i j
    have he := congrFun hw (i,j)
    simpa only [Finset.sum_apply,Pi.smul_apply,Matrix.row,Matrix.transpose_apply,hBA,Pi.zero_apply] using he
  have hBinj : Function.Injective (multiZero290 B).mulVec := Matrix.mulVec_injective_iff.mpr hBLI
  obtain ⟨j,hj⟩ := (multiZero290 B).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hBinj)
  let J := LinearMap.toMatrix' j
  have hJ : J * multiZero290 B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one,show Matrix.toLin' J = j from Matrix.toLin'.apply_symm_apply j]
    exact hj
  have hFB : F * multiZero290 B = 0 := by
    ext d l
    have he : coreQuotient152 D (literalRadial149 D l) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [hKer]
      exact Submodule.subset_span (Set.mem_range_self l)
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hBA,F,flatCore156,seedCore156,Matrix.of_apply,Matrix.zero_apply]
    simpa only [coreQuotient152,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,mul_comm] using congrFun he d
  have hVB (a : σ) : flatCore156 (Q a).val * multiZero290 B + F * multiJet290 a B = 0 := by
    ext d l
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, hBA,hD,
      F,flatCore156,seedCore156,Matrix.of_apply,Matrix.zero_apply]
    have he := huv (Q a) l d
    rw [show (∑ i, ∑ j, (Q a).val i j d * literalRadial149 D l i j) =
      ∑ i, ∑ j, literalRadial149 D l i j * (Q a).val i j d by simp [mul_comm], he]
    rw [neg_add_eq_zero]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i : Fin p => fun j : Col149 n => D.globalF i j d * (D.x l i * v (Q a) l j))]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring
  obtain ⟨W,hW,hWB,hWj⟩ := multiCoreJets290 B J F (fun a => flatCore156 (Q a).val) hJ hFB hVB
  have hFS : Function.Surjective F.mulVec := by
    intro z
    obtain ⟨t,ht⟩ := hSurj z
    refine ⟨fun ij => t ij.1 ij.2, ?_⟩
    funext d
    simpa only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,F,flatCore156,seedCore156,
      Matrix.of_apply,mul_comm,coreQuotient152,LinearMap.coe_mk,AddHom.coe_mk] using congrFun ht d
  have hBT : Function.Surjective (Bᵀ.map (eval 0)).mulVec := by
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨Jᵀ,?_⟩
    simpa only [multiZero290,Matrix.transpose_map,Matrix.transpose_mul,Matrix.transpose_one]
      using congrArg Matrix.transpose hJ
  have hWS : Function.Surjective (W.map (eval 0)).mulVec := by
    change Function.Surjective (multiZero290 W).mulVec
    rwa [hW]
  exact ⟨X,Y,J,W,hX,hY,hJ,hW,hWB,hWj,
    (generic_surjective W ⟨0,hWS⟩).and (generic_surjective Bᵀ ⟨0,hBT⟩)⟩

#print axioms fan_core_literal_multichart291
end
end RectangularH3.FortyEight.SmallWide
