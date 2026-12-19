import CoreFanLowTransverse287
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! On a principal-open chart, a kernel vector extends along any literal
polynomial parameter arc through that point. A single polynomial frame
is used before and after substitution. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
open scoped Matrix Polynomial
noncomputable section

theorem fan_weighted_eval_arc381 {σ : Type*} (p : MvPolynomial σ ℂ)
    (q : σ → Polynomial ℂ) :
    (eval₂Hom Polynomial.C q p).eval 0 = eval (fun i => (q i).eval 0) p := by
  change (Polynomial.evalRingHom 0) (p.eval₂ Polynomial.C q) = _
  rw [eval₂_comp_left]
  have h : (Polynomial.evalRingHom (0:ℂ)).comp Polynomial.C = RingHom.id ℂ := by
    ext z
    exact Polynomial.eval_C
  rw [h]
  rfl

theorem fan_weighted_generic_kernel_arc381 {σ I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) :
    Generic (fun x : σ → ℂ =>
      ∀ (path : σ → Polynomial ℂ), (fun i => (path i).eval 0)=x →
        ∀ u : J → ℂ, (A.map (eval x)) *ᵥ u = 0 →
          ∃ v : J → Polynomial ℂ, (fun j => (v j).eval 0)=u ∧
            (A.map (eval₂Hom Polynomial.C path)) *ᵥ v = 0) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨d,U,hU⟩ := fan_kernel_frame287 A
  have hAU : A*U=0 := by
    apply Matrix.ext
    intro i j
    by_contra hn
    have hG : Generic (fun x => eval x ((A*U) i j) ≠ 0) := ⟨_,hn,fun _ h => h⟩
    obtain ⟨x,hx,hne⟩ := (hU.and hG).nonempty
    have hc : (U.map (eval x)).col j∈range (U.map (eval x)).mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hc' : (U.map (eval x)).col j ∈ ker (A.map (eval x)).mulVecLin := hx ▸ hc
    have hp0 : (A.map (eval x)) *ᵥ (U.map (eval x)).col j = 0 := LinearMap.mem_ker.mp hc'
    have hp := congrFun hp0 i
    have hMat := congrFun (congrFun (show (A*U).map (eval x) = A.map (eval x) * U.map (eval x) from Matrix.map_mul) i) j
    change eval x ((A*U) i j) = (A.map (eval x)*(U.map (eval x))) i j at hMat
    rw [hMat] at hne
    exact hne hp
  refine hU.mono fun x hx path hpath u hu => ?_
  have hku : u∈ker (A.map (eval x)).mulVecLin := LinearMap.mem_ker.mpr hu
  rw [← hx] at hku
  obtain ⟨z,hz⟩ := hku
  let φ := eval₂Hom Polynomial.C path
  let v := U.map φ *ᵥ (Polynomial.C ∘ z)
  refine ⟨v,?_,?_⟩
  · funext j
    have hj := congrFun hz j
    change Polynomial.eval 0 (∑ k, φ (U j k)*Polynomial.C (z k))=u j
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,φ,fan_weighted_eval_arc381,hpath]
    exact hj
  · rw [show v=U.map φ *ᵥ (Polynomial.C ∘ z) from rfl,Matrix.mulVec_mulVec,
      ← Matrix.map_mul,hAU,Matrix.map_zero,Matrix.zero_mulVec]
    exact map_zero φ

#print axioms fan_weighted_generic_kernel_arc381
end
end RectangularH3.FortyEight.SmallWide
