import RecipientWitnessG59
import PairBlockG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]
def aug {R : Type*} (M : Matrix I J R) (y : I → R) : Matrix I (Option J) R :=
  fun i j => j.elim (y i) (M i)

omit [Fintype I] in
theorem aug_eval (M : Matrix I J ℂ) (y : I → ℂ) (u : Option J → ℂ) :
    (aug M y).mulVec u = u none • y + M.mulVec (fun j => u (some j)) := by
  funext i
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,aug,mul_comm]

theorem aug_surj (M : Matrix I J ℂ) (y : I → ℂ) (f : (I → ℂ) →ₗ[ℂ] ℂ)
    (hM : Function.Injective M.mulVec) (hm : Fintype.card I = Fintype.card J+1)
    (hf : ∀ q, f (M.mulVec q)=0) (hy : f y ≠ 0) :
    Function.Surjective (aug M y).mulVec := by
  classical
  let S := LinearMap.range M.mulVecLin
  have hsub : S ≤ LinearMap.ker f := by
    rintro _ ⟨q,rfl⟩
    exact LinearMap.mem_ker.mpr (hf q)
  have hfs : Function.Surjective f := by
    intro x
    refine ⟨(x / f y) • y,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy]
  have H := ranknull_low M hM hm
  have ha := S.finrank_quotient_add_finrank
  have hb := LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank ℂ ((I → ℂ) ⧸ S) = 1 at H
  rw [H] at ha
  rw [LinearMap.range_eq_top.2 hfs,finrank_top,Module.finrank_self] at hb
  have hs : S = LinearMap.ker f := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  intro x
  let t := f x / f y
  have hx : x - t • y ∈ S := by
    rw [hs,LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
  obtain ⟨q,hq⟩ := hx
  refine ⟨fun j => j.elim t q,?_⟩
  rw [aug_eval]
  change t • y + M.mulVec q = x
  rw [show M.mulVec q = _ from hq]
  abel

theorem aug_notMem (M : Matrix I J ℂ) (y : I → ℂ)
    (hm : Fintype.card I = Fintype.card J+1)
    (h : Function.Surjective (aug M y).mulVec) :
    y ∉ LinearMap.range M.mulVecLin := by
  classical
  intro hy
  obtain ⟨q,hq⟩ := hy
  have hs : Function.Surjective M.mulVec := by
    intro x
    obtain ⟨u,hu⟩ := h x
    rw [aug_eval,← hq] at hu
    exact ⟨u none • q + fun j => u (some j),by
      change M.mulVecLin (u none • q + fun j => u (some j)) = x
      rw [map_add,map_smul]
      exact hu⟩
  have hk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [LinearMap.range_eq_top.2 hs,finrank_top] at hk
  simp only [Module.finrank_fintype_fun_eq_card] at hk
  omega

def evalLin (f : I → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun q := ∑ i, f i*q i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_left_comm]

theorem evalLin_ann (M : Matrix I J ℂ) (f : I → ℂ)
    (h : ∀ j, ∑ i, f i * M i j = 0) (q : J → ℂ) :
    evalLin f (M.mulVec q) = 0 := by
  change (∑ i, f i * ∑ j, M i j * q j) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,h,zero_mul]
  simp
#print axioms aug_surj
#print axioms aug_notMem
end
end RectangularH3.G59
