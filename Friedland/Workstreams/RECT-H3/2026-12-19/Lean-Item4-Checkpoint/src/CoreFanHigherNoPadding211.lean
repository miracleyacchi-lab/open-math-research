import CoreFanHigherStep208

/-! Eliminate the zero component used in the general shear lemma:
the one-block appended row now has exactly the old codomain. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial

variable {K I J : Type*} [Field K] [DecidableEq I]
  {V Q : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Q] [Module K Q]

def higherPlainAppend211 (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) :
    ((I → V) × V) →ₗ[K] Q :=
  f.comp (LinearMap.fst K (I → V) V) + (f.comp correction).comp (LinearMap.snd K (I → V) V)

omit [DecidableEq I] [FiniteDimensional K V] in
theorem higherPlainAppend_apply211 (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V))
    (z : (I → V) × V) :
    higherPlainAppend211 f correction z = f (z.1+correction z.2) := by
  simp [higherPlainAppend211,map_add]

omit [DecidableEq I] [FiniteDimensional K V] in
theorem higherPlainAppend_ker211 (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) :
    LinearMap.ker (higherAppendMap207 f correction (0 : V →ₗ[K] V)) =
      LinearMap.ker (higherPlainAppend211 f correction) := by
  ext z
  simp only [LinearMap.mem_ker,higherAppendMap_apply207,higherPlainAppend_apply211,LinearMap.zero_apply]
  exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h rfl⟩

omit [DecidableEq I] [FiniteDimensional K V] in
theorem higherPlainAppend_onto211 (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V))
    (hf : Function.Surjective f) :
    Function.Surjective (higherPlainAppend211 f correction) := by
  intro q
  obtain ⟨u,hu⟩ := hf q
  exact ⟨(u,0),by simpa [higherPlainAppend_apply211] using hu⟩

theorem higherOneBlockNoPadding211
    (f : (I → V) →ₗ[K] Q) (old : Basis J K (LinearMap.ker f)) (hf : Function.Surjective f)
    (prev donor : I) (A : Module.End K V) (u v : Polynomial K)
    (hs : A.charpoly.Splits)
    (hz : u*A.charpoly+v*A.charpoly.derivative=1) :
    ∃ (eigen : Basis (A.charpoly.rootSet K) K V)
      (new : Basis (J ⊕ A.charpoly.rootSet K) K
        (LinearMap.ker (higherPlainAppend211 f (higherChange208 prev donor A)))),
      Function.Surjective (higherPlainAppend211 f (higherChange208 prev donor A)) ∧
      ∀ j, higherPhysicalRows207 (new (.inr j)).val =
        fun i => Option.elim i (1:K)
          (fun t => -((if t=prev then 1 else 0) + if t=donor then (j:K) else 0)) • eigen j := by
  obtain ⟨eig,B,hB⟩ := higherOneBlockStep208 f old prev donor A u v hs hz
  let e := LinearEquiv.ofEq _ _ (higherPlainAppend_ker211 f (higherChange208 prev donor A))
  refine ⟨eig,B.map e,higherPlainAppend_onto211 f _ hf,fun j => ?_⟩
  rw [Basis.map_apply]
  exact hB j

#print axioms higherOneBlockNoPadding211
end RectangularH3.FortyEight.SmallWide
