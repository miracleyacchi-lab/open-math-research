import CoreFanContactTensor286
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.LinearCombination

/-! Polynomial sections of the same moving annihilator give the radial
correction identity at order one. The scalar relation is supplied only
at the base point: it is never extended along the curve. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Polynomial
open scoped Matrix BigOperators
noncomputable section

def fanWeightedCoeff380 {K C : Type*} [Semiring K] (n : ℕ) (v : C → K[X]) : C → K :=
  fun p => (v p).coeff n

theorem fan_weighted_dot_coeff_one380 {K C : Type*} [CommSemiring K] [Fintype C]
    (u v : C → K[X]) :
    (u ⬝ᵥ v).coeff 1 =
      fanWeightedCoeff380 1 u ⬝ᵥ fanWeightedCoeff380 0 v +
      fanWeightedCoeff380 0 u ⬝ᵥ fanWeightedCoeff380 1 v := by
  have h : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} := by decide
  simp [dotProduct,fanWeightedCoeff380,Polynomial.coeff_mul,h,Finset.sum_add_distrib,add_comm]

theorem fan_weighted_moving_radial380
    {K C L T I : Type*} [Field K] [Fintype C] [Fintype L] [Fintype T] [Fintype I]
    (B : Matrix L C K[X]) (G : C → K[X]) (Gi : T → C → K[X])
    (R : I → C → K[X]) (X : T → C → K) (s : I → K) (o : I)
    (hB : B *ᵥ G=0) (hBi : ∀ i, B *ᵥ Gi i=0)
    (hCommon : ∀ i, fanWeightedCoeff380 0 (Gi i)=fanWeightedCoeff380 0 G)
    (hT : ∀ i, X i∈range ((B.map (fun p => p.coeff 0)).transpose).mulVecLin)
    (hFix : ∀ i, Gi i ⬝ᵥ (Polynomial.C ∘ X i)=0)
    (hR : ∀ i, G ⬝ᵥ R i=0)
    (hFixedRadial : ∀ i, i≠o → fanWeightedCoeff380 1 (R i)=0)
    (hRelation : ∑ i, X i = ∑ i, s i • fanWeightedCoeff380 0 (R i)) :
    s o * (fanWeightedCoeff380 0 G ⬝ᵥ fanWeightedCoeff380 1 (R o))=0 := by
  classical
  let G₀ := fanWeightedCoeff380 0 G
  let G₁ := fanWeightedCoeff380 1 G
  let B₀ := B.map (fun p => p.coeff 0)
  have hRow (i : T) (j : L) : B₀.row j ⬝ᵥ (G₁-fanWeightedCoeff380 1 (Gi i))=0 := by
    have h1 := congrArg (fun z : L → K[X] => (z j).coeff 1) hB
    have h2 := congrArg (fun z : L → K[X] => (z j).coeff 1) (hBi i)
    change ((B.row j ⬝ᵥ G).coeff 1)=0 at h1
    change ((B.row j ⬝ᵥ Gi i).coeff 1)=0 at h2
    rw [fan_weighted_dot_coeff_one380] at h1 h2
    rw [hCommon i] at h2
    change fanWeightedCoeff380 0 (B.row j) ⬝ᵥ
      (fanWeightedCoeff380 1 G-fanWeightedCoeff380 1 (Gi i))=0
    rw [dotProduct_sub]
    linear_combination h1-h2
  have hdot (i : T) : G₁ ⬝ᵥ X i=0 := by
    obtain ⟨q,hq⟩ := hT i
    change B₀.transpose *ᵥ q=X i at hq
    have hRel : B₀ *ᵥ (G₁-fanWeightedCoeff380 1 (Gi i))=0 :=
      funext (hRow i)
    have hgi := congrArg (fun p : K[X] => p.coeff 1) (hFix i)
    have hc0 : fanWeightedCoeff380 0 (Polynomial.C ∘ X i)=X i := by
      funext p; simp [fanWeightedCoeff380]
    have hc1 : fanWeightedCoeff380 1 (Polynomial.C ∘ X i)=0 := by
      funext p; simp [fanWeightedCoeff380]
    simp only [fan_weighted_dot_coeff_one380,hc0,hc1,dotProduct_zero,add_zero,
      Polynomial.coeff_zero] at hgi
    have hZero : (G₁-fanWeightedCoeff380 1 (Gi i)) ⬝ᵥ X i=0 := by
      rw [← hq, Matrix.dotProduct_transpose_mulVec, hRel,dotProduct_zero]
    rw [sub_dotProduct,hgi,sub_zero] at hZero
    exact hZero
  let D := (dotProductEquiv K C) G₁
  have he := congrArg D hRelation
  change D (∑ i, X i)=D (∑ i, s i • fanWeightedCoeff380 0 (R i)) at he
  simp only [map_sum,map_smul,smul_eq_mul] at he
  change (∑ i, G₁ ⬝ᵥ X i) = ∑ i, s i*(G₁ ⬝ᵥ fanWeightedCoeff380 0 (R i)) at he
  simp only [hdot,Finset.sum_const_zero] at he
  have hjet (i : I) : G₁ ⬝ᵥ fanWeightedCoeff380 0 (R i) =
      -(G₀ ⬝ᵥ fanWeightedCoeff380 1 (R i)) := by
    have hr := congrArg (fun p : K[X] => p.coeff 1) (hR i)
    simp only [fan_weighted_dot_coeff_one380,Polynomial.coeff_zero] at hr
    exact eq_neg_of_add_eq_zero_left hr
  rw [Finset.sum_eq_single o] at he
  · rw [hjet,mul_neg] at he
    exact neg_eq_zero.mp he.symm
  · intro i _ hi
    simp [hjet,hFixedRadial i hi]
  · simp

#print axioms fan_weighted_dot_coeff_one380
#print axioms fan_weighted_moving_radial380
end
