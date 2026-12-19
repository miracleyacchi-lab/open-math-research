import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Normalize all appended marked planes to the same residual projection
P by a genuine source-coordinate isomorphism of each plane. The target
image is unchanged by this normalization. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

universe u
variable {K V D : Type u} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup D] [Module K D]

def higherSurjCoordinates215 (P : V →ₗ[K] D) (s : D →ₗ[K] V)
    (hs : P.comp s = LinearMap.id) : V ≃ₗ[K] (P.ker × D) where
  toFun v := (⟨v-s (P v),by
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    have h := DFunLike.congr_fun hs (P v)
    exact sub_eq_zero.mpr h.symm⟩,P v)
  invFun x := x.1.val+s x.2
  left_inv v := sub_add_cancel v (s (P v))
  right_inv x := by
    have hx : P (x.1.val+s x.2) = x.2 := by
      rw [map_add,LinearMap.mem_ker.mp x.1.property, zero_add]
      exact DFunLike.congr_fun hs x.2
    apply Prod.ext
    · apply Subtype.ext
      change x.1.val+s x.2-s (P (x.1.val+s x.2)) = x.1.val
      rw [hx,add_sub_cancel_right]
    · exact hx
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x+y-s (P (x+y)) = (x-s (P x))+(y-s (P y))
      rw [map_add,map_add,add_sub_add_comm]
    · exact map_add P x y
  map_smul' t x := by
    apply Prod.ext
    · apply Subtype.ext
      change t • x-s (P (t • x)) = t • (x-s (P x))
      rw [map_smul,map_smul,smul_sub]
    · exact map_smul P t x

theorem higherNormalizeProjection215 [FiniteDimensional K V] [FiniteDimensional K D]
    (P Q : V →ₗ[K] D) (hP : Function.Surjective P) (hQ : Function.Surjective Q) :
    ∃ e : V ≃ₗ[K] V, Q.comp e.toLinearMap=P := by
  have hrP := LinearMap.range_eq_top.mpr hP
  have hrQ := LinearMap.range_eq_top.mpr hQ
  obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective hrP
  obtain ⟨t,ht⟩ := Q.exists_rightInverse_of_surjective hrQ
  have hKP := P.finrank_range_add_finrank_ker
  have hKQ := Q.finrank_range_add_finrank_ker
  rw [hrP,finrank_top] at hKP
  rw [hrQ,finrank_top] at hKQ
  let ek : P.ker ≃ₗ[K] Q.ker := LinearEquiv.ofFinrankEq _ _ (by omega)
  let a := higherSurjCoordinates215 P s hs
  let b := higherSurjCoordinates215 Q t ht
  let e := a.trans ((LinearEquiv.prodCongr ek (LinearEquiv.refl K D)).trans b.symm)
  refine ⟨e,?_⟩
  ext v
  change (b (b.symm (ek (a v).1, (a v).2))).2 = (a v).2
  rw [LinearEquiv.apply_symm_apply]

theorem higherNormalizedImage215 {W : Type u} [AddCommGroup W] [Module K W]
    (F : V →ₗ[K] W) (e : V ≃ₗ[K] V) :
    LinearMap.range (F.comp e.toLinearMap) = LinearMap.range F := by
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top]

#print axioms higherNormalizeProjection215
#print axioms higherNormalizedImage215
end RectangularH3.FortyEight.SmallWide
