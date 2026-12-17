import SecondJointMarked95
import PaperArcNormalize87
import PaperFibreSpecialize88

/-! Dominance in the full fixed-mark equation space, not merely ambient
projections, along common actual product deformations for all equations. -/
namespace RectangularH3.SecondReserve90
open Polynomial Matrix RectangularH3.Paper
open scoped Polynomial Matrix BigOperators

variable {K B : Type} [Field K] [DecidableEq K] [Infinite K] [Fintype B]

abbrev MarkCoordinates96 (I J R : Finset K) := CoeffGrid91 I.card J.card × ↥R

def markSystem96 (I J R : Finset K) (r : K) (marked : Set (TruncIdx91 I J R)) :
    Submodule K (MarkCoordinates96 I J R → K) where
  carrier := {z | ∀ i ∈ marked, ∀ u, ∑ j, truncCoeff91 I J R r i j * z (j,u) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi u
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx i hi u,hy i hi u,add_zero]
  smul_mem' := by
    intro a x hx i hi u
    have h : (∑ j, truncCoeff91 I J R r i j * (a * x (j,u))) =
        a * (∑ j, truncCoeff91 I J R r i j * x (j,u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    change (∑ j, truncCoeff91 I J R r i j * (a * x (j,u))) = 0
    rw [h,hx i hi u,mul_zero]

def actualMarkSystems96 (I J R : Finset K) (r : K) (marked : Set (TruncIdx91 I J R))
    (b : Module.Basis B K (markSystem96 I J R r marked)) : Set (B → K) :=
  {v | let z : MarkCoordinates96 I J R → K := b.equivFun.symm v
       ∃ V : Matrix (TruncIdx91 I J R) (CoeffGrid91 I.card J.card) K,
         (∀ i, ∃ f g : K[X], V i = coeffProduct91 I.card J.card f g) ∧
         (∀ i ∈ marked, V i = truncCoeff91 I J R r i) ∧
         (∀ i u, ∑ j, V i j * z (j,u) = 0) ∧
         (Matrix.of fun (j : CoeffGrid91 I.card J.card) (u : ↥R) => z (j,u)).rank = Fintype.card ↥R ∧
         V.rank = Fintype.card (TruncIdx91 I J R)}

theorem actual_mark_systems_dense96 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (b : Module.Basis B K (markSystem96 I J R r marked)) :
    PolynomialDense88 (actualMarkSystems96 I J R r marked b) := by
  classical
  let E := MarkCoordinates96 I J R
  let L := markSystem96 I J R r marked
  obtain ⟨g,hg⟩ := b.equivFun.toLinearMap.exists_extend
  have lin_coord (x : L) : g (x : E → K) = b.equivFun x :=
    DFunLike.congr_fun hg x
  let z₀ : E → K := fun a => retainedPower95 a.2 a.1
  have hS : PaperDominance57.ArcDirections (actualMarkSystems96 I J R r marked b) (g z₀) := by
    apply regular_arcs_directions87
    intro v
    let z₁ : L := b.equivFun.symm v
    obtain ⟨V,ψ,d,hprod,h0,hfixed,hdata,hψ0,hψ1,hd,hrank⟩ := joint_marked_actual95 I J R
      hIJ hR r hr marked (fun u j => (z₁ : E → K) (j,u)) z₁.property
    let p (l : B) : K[X] := ∑ a : E, C (g (Pi.single a 1) l) * ψ a.1 a.2
    have expand (x : E → K) (l : B) : ∑ a : E, g (Pi.single a 1) l * x a = g x l := by
      calc
        _ = g (∑ a : E, (x a) • Pi.single a 1) l := by
          rw [map_sum,Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro a _
          rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
        _ = _ := by
          apply congrArg (fun y : E → K => g y l)
          funext a
          simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
          rw [Finset.sum_eq_single a]
          · rw [if_pos rfl]
          · intro z _ hz
            exact if_neg (Ne.symm hz)
          · simp
    have pev (t : K) (l : B) : (p l).eval t = g (fun a : E => (ψ a.1 a.2).eval t) l := by
      simp only [p,eval_finsetSum,eval_mul,eval_C,expand]
    have pzero (l : B) : (p l).eval 0 = g z₀ l := by
      simp only [pev,hψ0,z₀]
    have pjet (l : B) : (p l).derivative.eval 0 = v l := by
      simp only [p,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,hψ1,expand]
      rw [lin_coord]
      exact congrFun (b.equivFun.apply_symm_apply v) l
    refine ⟨fun l => (p l - C (g z₀ l))*d,d,hd,fun l => ?_,fun l => ?_,fun t ht => ?_⟩
    · simp [pzero l]
    · rw [derivative_mul]
      simp only [derivative_sub,derivative_C,sub_zero,eval_add,eval_mul,eval_sub,eval_C,
        pjet l,pzero l,sub_self,zero_mul,add_zero, mul_div_cancel_right₀ _ hd]
    let x : L := ⟨fun a : E => (ψ a.1 a.2).eval t, fun i hi u => by
      simpa only [hfixed i hi t] using hdata t i u⟩
    have hx (l : B) : ((p l - C (g z₀ l))*d).eval t / d.eval t + g z₀ l = b.equivFun x l := by
      simp only [eval_mul,eval_sub,eval_C,mul_div_cancel_right₀ _ ht,sub_add_cancel,pev,← lin_coord]
      rfl
    have hh := funext hx
    rw [hh]
    change ∃ V' : Matrix (TruncIdx91 I J R) (CoeffGrid91 I.card J.card) K, _
    simp only [LinearEquiv.symm_apply_apply]
    refine ⟨(Matrix.of V).map (evalRingHom t),?_,?_,?_,(hrank t ht).1,(hrank t ht).2⟩
    · intro i
      obtain ⟨f,g,df,dg,hu⟩ := hprod i
      exact ⟨f+t•df,g+t•dg,funext fun j => by
        change (V i j).eval t = _
        rw [hu,product_arc_eval93]⟩
    · intro i hi
      exact funext (hfixed i hi t)
    · exact hdata t
  exact fun p hp => PaperDominance57.separates hS p hp

#print axioms actual_mark_systems_dense96
end RectangularH3.SecondReserve90
