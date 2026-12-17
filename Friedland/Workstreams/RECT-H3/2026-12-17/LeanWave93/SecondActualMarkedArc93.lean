import SecondReserveMarkedJet92
import SecondMovingKernel92

/-! The marked jet is the first jet of literal products of affine factors.
No independent coefficient motion of a rank-one product is assumed. -/
namespace RectangularH3.SecondReserve90
open Polynomial Matrix RectangularH3.Paper
open scoped Polynomial Matrix
variable {K : Type*} [Field K]

noncomputable def factorArc93 (f df : K[X]) (k : ℕ) : K[X] :=
  C (f.coeff k) + X * C (df.coeff k)

noncomputable def productArc93 (p q : Nat) (f g df dg : K[X]) :
    CoeffGrid91 p q → K[X] :=
  fun ij => factorArc93 f df ij.1.val * factorArc93 g dg ij.2.val

theorem factor_arc_eval93 (f df : K[X]) (k : ℕ) (t : K) :
    (factorArc93 f df k).eval t = (f + t • df).coeff k := by
  simp only [factorArc93,eval_add,eval_mul,eval_X,eval_C,coeff_add,coeff_smul,smul_eq_mul]

theorem product_arc_eval93 (p q : Nat) (f g df dg : K[X]) (t : K)
    (i : CoeffGrid91 p q) :
    (productArc93 p q f g df dg i).eval t =
       coeffProduct91 p q (f + t • df) (g + t • dg) i := by
  rw [productArc93, eval_mul, factor_arc_eval93, factor_arc_eval93]
  rfl

theorem product_arc_jet93 (p q : Nat) (f g df dg : K[X]) (i : CoeffGrid91 p q) :
    (productArc93 p q f g df dg i).derivative.eval 0 =
      (coeffProduct91 p q df g + coeffProduct91 p q f dg) i := by
  simp [productArc93,factorArc93,derivative_mul,coeffProduct91]

/-- The affine curves realize all retained evaluations to first order and
keep the marked products literally unchanged at every parameter. -/
theorem marked_actual_grid_arc93 [DecidableEq K] (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (rhs : TruncIdx91 I J R → ↥R → K) (hm : ∀ i ∈ marked, rhs i = 0) :
    ∃ du dv : TruncIdx91 I J R → K[X],
      (∀ i ∈ marked, du i = 0 ∧ dv i = 0) ∧
      (∀ i k, I.card ≤ k → (du i).coeff k = 0) ∧
      (∀ i k, J.card ≤ k → (dv i).coeff k = 0) ∧
      (∀ i (t : ↥R), evalGrid91 t.val t.val (fun j =>
          (productArc93 I.card J.card (truncFactors91 I J R r i).1
            (truncFactors91 I J R r i).2 (du i) (dv i) j).derivative.eval 0) = rhs i t) ∧
      ∀ i ∈ marked, ∀ s : K, ∀ j,
        (productArc93 I.card J.card (truncFactors91 I J R r i).1
          (truncFactors91 I J R r i).2 (du i) (dv i) j).eval s = truncCoeff91 I J R r i j := by
  obtain ⟨u,v,hfix,hu,hv,hjet⟩ := fixed_mark_jets92 I J R hIJ hR r hr marked rhs hm
  refine ⟨u,v,hfix,hu,hv,?_,?_⟩
  · intro i t
    have hdu : (u i).natDegree ≤ I.card :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hu i k (Nat.le_of_lt hk)
    have hdv : (v i).natDegree ≤ J.card :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hv i k (Nat.le_of_lt hk)
    obtain ⟨hf,hg⟩ := trunc_factors_degrees91 I J R r i
    have he : (fun j : CoeffGrid91 I.card J.card =>
        (productArc93 I.card J.card (truncFactors91 I J R r i).1
          (truncFactors91 I J R r i).2 (u i) (v i) j).derivative.eval 0) =
            coeffProduct91 I.card J.card (u i) (truncFactors91 I J R r i).2 +
            coeffProduct91 I.card J.card (truncFactors91 I J R r i).1 (v i) :=
      funext fun j => product_arc_jet93 _ _ _ _ _ _ j
    rw [he,map_add,eval_coeff_product91 _ _ _ _ hdu hg,eval_coeff_product91 _ _ _ _ hf hdv]
    exact hjet i t
  · intro i hi s j
    simp only [product_arc_eval93,(hfix i hi).1,(hfix i hi).2,smul_zero,add_zero,truncCoeff91]

#print axioms marked_actual_grid_arc93
end RectangularH3.SecondReserve90
