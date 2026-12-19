import CoreFanHigherLiteral207
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-! HIGHER §3's first h rows. In the initial physical decomposition
the first h−1 images are coordinate blocks, and the last row can meet
them only with the same residual second-factor vector. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

variable {K I : Type*} [Field K]
  {V D : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup D] [Module K D]

def higherProjection211 (F : V →ₗ[K] ((I → V) × D)) : V →ₗ[K] D :=
  (LinearMap.snd K (I → V) D).comp F

def higherBlock211 (F : V →ₗ[K] ((I → V) × D)) (i : I) : V →ₗ[K] V :=
  (LinearMap.proj i).comp ((LinearMap.fst K (I → V) D).comp F)

def higherCoordinateEquiv211 (E : I → V ≃ₗ[K] V) : (I → V) ≃ₗ[K] (I → V) where
  toFun u i := E i (u i)
  invFun u i := (E i).symm (u i)
  left_inv u := funext fun i => (E i).symm_apply_apply (u i)
  right_inv u := funext fun i => (E i).apply_symm_apply (u i)
  map_add' u v := funext fun i => map_add (E i) (u i) (v i)
  map_smul' a u := funext fun i => map_smul (E i) a (u i)

def higherFirstCorrection211 (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V) :
    V →ₗ[K] (I → V) :=
  (higherCoordinateEquiv211 E).symm.toLinearMap.comp ((LinearMap.fst K (I → V) D).comp F)

theorem higherFirstExtensions211 (F : V →ₗ[K] ((I → V) × D))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype)) :
    ∃ E : I → V ≃ₗ[K] V, ∀ x : (higherProjection211 F).ker, ∀ i,
      higherFirstCorrection211 F E x.val i = x.val := by
  classical
  have h (i : I) : ∃ e : V ≃ₗ[K] V, ∀ x : (higherProjection211 F).ker,
      e x.val = higherBlock211 F i x.val := by
    let a := (higherBlock211 F i).comp (higherProjection211 F).ker.subtype
    obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective a (inj i))
    exact ⟨e,fun x => (he x).symm⟩
  choose E hE using h
  refine ⟨E,fun x i => ?_⟩
  change (E i).symm (higherBlock211 F i x.val) = x.val
  rw [← hE i x, LinearEquiv.symm_apply_apply]

def higherFirstRecord211 (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V) :
    ((I → V) × V) →ₗ[K] ((I → V) × D) :=
  higherAppendMap207 (higherCoordinateEquiv211 E).toLinearMap (higherFirstCorrection211 F E)
    (higherProjection211 F)

omit [FiniteDimensional K V] in
theorem higherFirstRecord_apply211 (F : V →ₗ[K] ((I → V) × D)) (E : I → V ≃ₗ[K] V)
    (z : (I → V) × V) :
    higherFirstRecord211 F E z =
      ((fun i => E i (z.1 i) + higherBlock211 F i z.2), higherProjection211 F z.2) := by
  rw [higherFirstRecord211,higherAppendMap_apply207]
  apply Prod.ext
  · funext i
    change E i (z.1 i + (E i).symm (higherBlock211 F i z.2)) = _
    rw [map_add,LinearEquiv.apply_symm_apply]
  · rfl

/-- The initial kernel is precisely the graph of the kernel of P.
Each graph basis vector is one literal rank-one product, with
coefficient -1 on every old row and +1 on the new row. -/
theorem higherFirstRecord_basis211 (F : V →ₗ[K] ((I → V) × D))
    (onto : Function.Surjective (higherProjection211 F))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype))
    {J : Type*} (b : Basis J K (higherProjection211 F).ker) :
    ∃ (E : I → V ≃ₗ[K] V) (B : Basis J K (higherFirstRecord211 F E).ker),
      Function.Surjective (higherFirstRecord211 F E) ∧
      ∀ j, higherPhysicalRows207 (B j).val =
        fun i => Option.elim i (1 : K) (fun _ => -1) • (b j).val := by
  obtain ⟨E,hE⟩ := higherFirstExtensions211 F inj
  let e := higherCoordinateEquiv211 E
  let c := higherFirstCorrection211 F E
  let P := higherProjection211 F
  let u := higherAppendKernel207 e.toLinearMap c P
  have h0 (x : LinearMap.ker e.toLinearMap) : x=0 := by
    apply Subtype.ext
    apply e.injective
    exact (LinearMap.mem_ker.mp x.property).trans (map_zero e).symm
  let er : (LinearMap.ker e.toLinearMap × LinearMap.ker P) ≃ₗ[K] LinearMap.ker P :=
    { toFun := Prod.snd
      invFun := fun x => (0,x)
      left_inv := fun x => Prod.ext (h0 x.1).symm rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨E,b.map (u.trans er).symm,higherAppendOnto207 _ _ _ e.surjective onto,?_⟩
  intro j
  let b' : Basis J K P.ker := b
  change higherPhysicalRows207 ((b'.map (u.trans er).symm) j).val = _
  have hj := Basis.map_apply b' (u.trans er).symm j
  have hh := congrArg (fun x : (higherAppendMap207 e.toLinearMap c P).ker =>
    higherPhysicalRows207 x.val) hj
  refine hh.trans ?_
  change higherPhysicalRows207 (u.symm (0,b j)).val = _
  exact higherAppendRankOne207 e.toLinearMap c P (b j) (fun _ => 1)
    (fun i => by simpa only [one_smul] using hE (b j) i)

#print axioms higherFirstRecord_basis211
end RectangularH3.FortyEight.SmallWide
