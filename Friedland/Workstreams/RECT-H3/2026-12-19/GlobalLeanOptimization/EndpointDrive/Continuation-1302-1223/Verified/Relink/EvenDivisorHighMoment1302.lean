import EvenDivisorMarkedMoment1302
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- The coefficient extraction required in V24 §6.15 and §6.159 for arbitrary
interval widths. Specialize the original distinct labels to all m-th roots
of unity: monomials are the paper's P_s (H=T^m-1). Wrapped terms have degree
<h, hence cannot contribute to marks of degree ≥ h. -/
theorem exists_high_moment_frame1302 (m : ℕ) (hm : 0<m) :
    ∃ (t : Fin m→ℂ) (w : Fin m→Fin m→ℂ),
      Function.Injective t ∧ (∀ i,t i^m=1) ∧
      (∀ a : Fin m, ∀ s h : ℕ, s<m → h≤a.val →
        (∑ i,t i^(s+h)*w a i)=if s+h=a.val then 1 else 0) := by
  classical
  let z : ℂ := Complex.exp (2*Real.pi*Complex.I/(m:ℂ))
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  let t : Fin m→ℂ := fun i=>z^i.val
  have ht : Function.Injective t := by
    intro i j h
    exact Fin.ext (hz.pow_inj i.isLt j.isLt h)
  have ht1 : ∀ i,t i^m=1 := by
    intro i
    simp only [t,← pow_mul]
    rw [Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  let M := (Matrix.vandermonde t).transpose
  have hd : M.det≠0 := by
    change (Matrix.vandermonde t).transpose.det≠0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hM : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  choose w hw using fun a : Fin m =>
    hM (fun p=>if p=a then 1 else 0)
  have hw' (a p : Fin m) : (∑ i,t i^p.val*w a i)=if p=a then 1 else 0 := by
    simpa [M,Matrix.mulVec,dotProduct,Matrix.vandermonde] using congrFun (hw a) p
  refine ⟨t,w,ht,ht1,?_⟩
  intro a s h hs ha
  by_cases hsh:s+h<m
  · let p : Fin m := ⟨s+h,hsh⟩
    simpa [p,Fin.ext_iff] using hw' a p
  · let p : Fin m := ⟨s+h-m,by omega⟩
    have hp : p≠a := by
      intro e
      have e' := congrArg Fin.val e
      dsimp [p] at e'
      omega
    have hpow (i : Fin m) : t i^(s+h)=t i^p.val := by
      rw [show s+h=m+p.val by dsimp [p]; omega,pow_add,ht1 i,one_mul]
    simp only [hpow,hw',if_neg hp,if_neg (show s+h≠a.val by omega)]
#print axioms exists_high_moment_frame1302
end RectangularH3.EvenDivisor
