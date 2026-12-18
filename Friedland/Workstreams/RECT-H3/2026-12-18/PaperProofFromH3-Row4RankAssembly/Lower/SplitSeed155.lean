import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.SmallWide.SplitReverse153

open LinearMap Submodule

/-- With the successor already fixed, lift a prescribed full-rank
coefficient projection to an injective physical owner.  Only the
coefficient kernel is embedded in the successor subspace. -/
theorem lift_fullspark_seed
    {F I M T : Type*} [Field F]
    [AddCommGroup I] [Module F I] [AddCommGroup M] [Module F M]
    [AddCommGroup T] [Module F T]
    (A : M →ₗ[F] T) (P : I →ₗ[F] T)
    (hA : Function.Surjective A) (hP : Function.Surjective P)
    (J : P.ker →ₗ[F] A.ker) (hJ : Function.Injective J) :
    ∃ Y : I →ₗ[F] M, A.comp Y=P ∧ Function.Injective Y := by
  obtain ⟨S,hS⟩ := A.exists_rightInverse_of_surjective (range_eq_top.mpr hA)
  obtain ⟨T₀,hT₀⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hP)
  have s_apply (x : T) : A (S x)=x := DFunLike.congr_fun hS x
  have t_apply (x : T) : P (T₀ x)=x := DFunLike.congr_fun hT₀ x
  let W : I →ₗ[F] P.ker :=
    (LinearMap.id-T₀.comp P).codRestrict P.ker (fun x => by
      change P (x-T₀ (P x))=0
      rw [map_sub,t_apply,sub_self])
  let Y : I →ₗ[F] M := S.comp P + A.ker.subtype.comp (J.comp W)
  have hY : A.comp Y=P := by
    apply LinearMap.ext
    intro x
    change A (S (P x)+(J (W x):M))=P x
    rw [map_add,s_apply,LinearMap.mem_ker.mp (J (W x)).property,add_zero]
  refine ⟨Y,hY,?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hy : Y x=0 := hx
  have hp : P x=0 := by rw [← DFunLike.congr_fun hY x]; change A (Y x)=0; rw [hy,map_zero]
  have hWx : (W x:I)=x := by
    change x-T₀ (P x)=x
    rw [hp,map_zero,sub_zero]
  have hy' : (J (W x):M)=0 := by
    change S (P x)+(J (W x):M)=0 at hy
    rwa [hp,map_zero,zero_add] at hy
  have hWx' : W x=0 := hJ (by
    apply Subtype.ext
    rw [map_zero]
    exact hy')
  rw [Submodule.mem_bot, ← hWx, hWx']; rfl

theorem lift_fullspark_seed_of_dimensions
    {F I M T : Type*} [Field F]
    [AddCommGroup I] [Module F I] [AddCommGroup M] [Module F M]
    [AddCommGroup T] [Module F T] [FiniteDimensional F I] [FiniteDimensional F M]
    (A : M →ₗ[F] T) (P : I →ₗ[F] T)
    (hA : Function.Surjective A) (hP : Function.Surjective P)
    (hd : Module.finrank F P.ker ≤ Module.finrank F A.ker) :
    ∃ Y : I →ₗ[F] M, A.comp Y=P ∧ Function.Injective Y := by
  let bP := Module.finBasis F P.ker
  let bA := Module.finBasis F A.ker
  let e := Fin.castLEEmb hd
  let J := bP.constr F (bA ∘ e)
  have hs := bA.linearIndependent.comp e e.injective
  exact lift_fullspark_seed A P hA hP J (bP.injective_constr_of_linearIndependent hs)

#print axioms lift_fullspark_seed
end RectangularH3.SmallWide.SplitReverse153
