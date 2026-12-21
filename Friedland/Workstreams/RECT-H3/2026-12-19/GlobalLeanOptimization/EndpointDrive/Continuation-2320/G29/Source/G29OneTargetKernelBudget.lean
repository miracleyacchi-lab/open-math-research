import G29OneTargetFullSparkChart
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem full_spark_surj {m k : Nat} (hkm : k≤m)
    (F : Matrix (Fin k) (Fin m) ℂ)
    (hF : ∀ e : Fin k ↪ Fin m, Function.Injective (F.submatrix id e).mulVec) :
    Function.Surjective F.mulVec := by
  classical
  let e : Fin k ↪ Fin m := ⟨Fin.castLE hkm, fun x y h => Fin.ext (congrArg (fun z : Fin m => z.val) h)⟩
  let B : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun u j => if u=e j then 1 else 0
  have he : F*B = F.submatrix id e := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
    · simp [B]
    · intro a _ ha
      simp [B,ha]
    · simp
  have h : Function.Surjective (F*B).mulVec := by
    rw [he]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp (hF e))
  intro y
  obtain ⟨v,hv⟩ := h y
  exact ⟨B.mulVec v,(Matrix.mulVec_mulVec _ _ _).trans hv⟩

/-- A full quotient's kernel is a complete coordinate frame of exactly
m−k columns; both injectivity and spanning of the literal kernel are returned. -/
theorem native_kernel_budget {m k : Nat}
    (F : Matrix (Fin k) (Fin m) ℂ) (hF : Function.Surjective F.mulVec) :
    ∃ N : Matrix (Fin m) (Fin (m-k)) ℂ,
      Function.Injective N.mulVec ∧
      ∀ x, F.mulVec x = 0 ↔ ∃ w, N.mulVec w=x := by
  let f := Matrix.toLin' F
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hF y
    exact ⟨x,(Matrix.toLin'_apply F x).trans hx⟩
  have hd := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hd
  have he : Module.finrank ℂ (Fin (m-k) → ℂ) = Module.finrank ℂ f.ker := by
    rw [Module.finrank_fin_fun]
    omega
  let E := LinearEquiv.ofFinrankEq (Fin (m-k) → ℂ) f.ker he
  let N := Matrix.toLin'.symm (f.ker.subtype.comp E.toLinearMap)
  have hN (w : Fin (m-k) → ℂ) : N.mulVec w = (E w).val := by
    rw [← Matrix.toLin'_apply]
    exact LinearMap.congr_fun (Matrix.toLin'.apply_symm_apply _) w
  refine ⟨N,?_,?_⟩
  · intro u w h
    rw [hN,hN] at h
    exact E.injective (Subtype.ext h)
  · intro x
    constructor
    · intro hx
      have hh : x ∈ f.ker := LinearMap.mem_ker.mpr (by simpa [f, Matrix.toLin'_apply] using hx)
      obtain ⟨w,hw⟩ := E.surjective ⟨x,hh⟩
      exact ⟨w,(hN w).trans (congrArg Subtype.val hw)⟩
    · rintro ⟨w,rfl⟩
      rw [hN]
      exact LinearMap.mem_ker.mp (E w).property

#print axioms full_spark_surj
#print axioms native_kernel_budget
end RectangularH3.G29OneTarget
