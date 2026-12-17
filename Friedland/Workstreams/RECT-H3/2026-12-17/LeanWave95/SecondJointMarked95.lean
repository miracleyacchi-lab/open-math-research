import SecondPhysicalCovector93
import PaperPolynomialRankGuard91

/-! All retained equations move simultaneously. The same actual factor
motion serves every retained equation and there is a common regular pivot. -/
namespace RectangularH3.SecondReserve90
open Polynomial Matrix RectangularH3.Paper
open scoped Polynomial Matrix BigOperators

variable {K : Type} [Field K] [DecidableEq K]

noncomputable def retainedPower95 {p q : Nat} {R : Finset K}
    (u : ↥R) (j : CoeffGrid91 p q) : K := u.val^j.1.val * u.val^j.2.val

theorem retained_independent95 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) :
    LinearIndependent K (retainedPower95 (p:=I.card) (q:=J.card) (R:=R)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  obtain ⟨f,hf⟩ := diagonal_onto91 I J R hIJ hR r hr (fun u => if u = i then 1 else 0)
  have hzero (j : CoeffGrid91 I.card J.card) : ∑ u : ↥R, g u * retainedPower95 u j = 0 := by
    have h := congrFun hg j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
  have hEval (u : ↥R) : ∑ j, f j * retainedPower95 u j = if u = i then 1 else 0 :=
    congrFun hf u
  have hz : ∑ u : ↥R, g u * (if u = i then 1 else 0) = 0 := by
    simp only [← hEval,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, f j * (∑ u : ↥R, g u * retainedPower95 u j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by ac_rfl
      _ = 0 := by simp only [hzero,mul_zero,Finset.sum_const_zero]
  simpa [Finset.sum_ite_eq',mul_ite] using hz

theorem joint_marked_actual95 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (dc : ↥R → CoeffGrid91 I.card J.card → K)
    (hm : ∀ i ∈ marked, ∀ u, ∑ j, truncCoeff91 I J R r i j * dc u j = 0) :
    ∃ (V : TruncIdx91 I J R → CoeffGrid91 I.card J.card → K[X])
      (ψ : Matrix (CoeffGrid91 I.card J.card) ↥R K[X]) (d : K[X]),
      (∀ i, ∃ f g df dg : K[X], V i = productArc93 I.card J.card f g df dg) ∧
      (∀ i j, (V i j).eval 0 = truncCoeff91 I J R r i j) ∧
      (∀ i ∈ marked, ∀ s : K, ∀ j, (V i j).eval s = truncCoeff91 I J R r i j) ∧
      (∀ s i u, ∑ j, (V i j).eval s * (ψ j u).eval s = 0) ∧
      (∀ j u, (ψ j u).eval 0 = retainedPower95 u j) ∧
      (∀ j u, (ψ j u).derivative.eval 0 = dc u j) ∧
      d.eval 0 ≠ 0 ∧ (∀ s, d.eval s ≠ 0 →
        (ψ.map (evalRingHom s)).rank = Fintype.card ↥R ∧
        ((Matrix.of V).map (evalRingHom s)).rank = Fintype.card (TruncIdx91 I J R)) := by
  classical
  let rhs : TruncIdx91 I J R → ↥R → K := fun i u => -∑ j, truncCoeff91 I J R r i j * dc u j
  have hfix (i) (hi : i ∈ marked) : rhs i = 0 := by
    funext u
    simp only [rhs,hm i hi u,neg_zero,Pi.zero_apply]
  obtain ⟨du,dv,_,_,_,hjet,hfixed⟩ := marked_actual_grid_arc93 I J R hIJ hR r hr marked rhs hfix
  let V := fun i => productArc93 I.card J.card (truncFactors91 I J R r i).1
    (truncFactors91 I J R r i).2 (du i) (dv i)
  have h0 (i j) : (V i j).eval 0 = truncCoeff91 I J R r i j := by
    simp [V,product_arc_eval93,truncCoeff91]
  let W : Matrix (TruncIdx91 I J R) (CoeffGrid91 I.card J.card) K[X] := Matrix.of V
  let M := jet0Mat83 W
  have hmcol : Mᵀ.col = truncCoeff91 I J R r := funext fun i => funext fun j => h0 i j
  have hind : LinearIndependent K Mᵀ.col := by
    rw [hmcol]
    exact trunc_coeff_independent91 I J R hIJ r hr
  obtain ⟨e,he⟩ := choose_physical_rows89 Mᵀ hind
  have he' : (M.submatrix id e).det ≠ 0 := by
    have hEq : Mᵀ.submatrix e id = (M.submatrix id e)ᵀ := rfl
    rwa [hEq,Matrix.det_transpose] at he
  have hz (u : ↥R) (i : TruncIdx91 I J R) :
      ∑ j, (W i j).eval 0 * retainedPower95 u j = 0 := by
    simp only [show ∀ i j, (W i j).eval 0 = truncCoeff91 I J R r i j from h0]
    exact congrArg (fun f : ↥R → K => f u) (truncKernelRow91 I J R hIJ hR r hr i).property
  have hd (u : ↥R) (i : TruncIdx91 I J R) :
      ∑ j, ((W i j).derivative.eval 0 * retainedPower95 u j +
        (W i j).eval 0 * dc u j) = 0 := by
    rw [Finset.sum_add_distrib]
    change evalGrid91 u.val u.val (fun j => (V i j).derivative.eval 0) + ∑ j, (V i j).eval 0 * dc u j = 0
    rw [show evalGrid91 u.val u.val (fun j => (V i j).derivative.eval 0) = rhs i u from hjet i u]
    simp only [h0,rhs,neg_add_cancel]
  choose ψ hψ hψ0 hψ1 using fun u : ↥R =>
    moving_original_rows93 W e he' (retainedPower95 u) (dc u) (hz u) (hd u)
  let A : Matrix (CoeffGrid91 I.card J.card) ↥R K[X] := Matrix.of (fun j u => ψ u j)
  have heval : (A.map (evalRingHom 0)).col = retainedPower95 := by
    funext u j
    exact hψ0 u j
  have hlin : LinearIndependent K (A.map (evalRingHom 0)).col := by
    rw [heval]
    exact retained_independent95 I J R hIJ hR r hr
  have hfull : (A.map (evalRingHom 0)).rank = Fintype.card ↥R := by
    rw [← Matrix.rank_transpose]
    exact LinearIndependent.rank_matrix hlin
  obtain ⟨d,hd₀,hd'⟩ := polynomial_rank_guard91 A 0 (fun s =>
    hfull ▸ (Matrix.rank_le_card_width (A.map (evalRingHom s))))
  have hWfull : (W.map (evalRingHom 0)).rank = Fintype.card (TruncIdx91 I J R) :=
    LinearIndependent.rank_matrix hind
  obtain ⟨g,hg₀,hg'⟩ := polynomial_rank_guard91 W 0 (fun s =>
    hWfull ▸ (Matrix.rank_le_card_height (W.map (evalRingHom s))))
  refine ⟨V,A,d*g,fun i => ⟨_,_,_,_,rfl⟩,h0,hfixed,fun s i u => hψ u s i,
    fun j u => hψ0 u j,fun j u => hψ1 u j,?_,fun s hs => ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero hd₀ hg₀
  · rw [eval_mul,mul_ne_zero_iff] at hs
    exact ⟨(hd' s hs.1).trans hfull,(hg' s hs.2).trans hWfull⟩

#print axioms joint_marked_actual95
end RectangularH3.SecondReserve90
