import CoreFanHigherNoPadding211

/-! The same-basis invariant for repeated HIGHER steps:
every old product is preserved with a zero new slot, and every new
basis vector is a physical rank-one product. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial

variable {K I J : Type*} [Field K] [DecidableEq I]
  {V Q : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Q] [Module K Q]

omit [DecidableEq I] [FiniteDimensional K V] in
theorem higherAppendBasis_old212 {D H : Type*} [AddCommGroup D] [Module K D]
    (f : (I → V) →ₗ[K] Q) (correction : V →ₗ[K] (I → V)) (q : V →ₗ[K] D)
    (old : Basis J K (LinearMap.ker f)) (fresh : Basis H K (LinearMap.ker q)) (j : J) :
    (higherAppendBasis207 f correction q old fresh (.inl j)).val = ((old j).val,0) := by
  have he : (old.prod fresh) (.inl j) = (old j,0) :=
    Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
  unfold higherAppendBasis207
  rw [Basis.map_apply, he]
  change ((old j).val - correction 0, 0) = ((old j).val,0)
  rw [map_zero,sub_zero]

theorem higherOneBlockAllProducts212
    (f : (I → V) →ₗ[K] Q) (old : Basis J K (LinearMap.ker f)) (hf : Function.Surjective f)
    (hold : ∀ j, ∃ (a : I → K) (v : V), (old j).val = fun i => a i • v)
    (prev donor : I) (A : Module.End K V) (u v : Polynomial K) (hs : A.charpoly.Splits)
    (hz : u*A.charpoly+v*A.charpoly.derivative=1) :
    ∃ new : Basis (J ⊕ A.charpoly.rootSet K) K
        (LinearMap.ker (higherPlainAppend211 f (higherChange208 prev donor A))),
      Function.Surjective (higherPlainAppend211 f (higherChange208 prev donor A)) ∧
      (∀ j, (new (.inl j)).val = ((old j).val,0)) ∧
      ∀ j, ∃ (a : Option I → K) (v : V), higherPhysicalRows207 (new j).val = fun i => a i • v := by
  obtain ⟨eig,hEig⟩ := higherEigenbasisOfBezout207 A u v (by simpa using hs) hz
  let c := higherChange208 prev donor A
  let fresh := eig.map (higherFreeRow208 (K:=K))
  let B := higherAppendBasis207 f c (0 : V →ₗ[K] V) old fresh
  let e := LinearEquiv.ofEq _ _ (higherPlainAppend_ker211 f c)
  let new := B.map e
  have hv (j : J ⊕ A.charpoly.rootSet K) : (new j).val = (B j).val := by
    change ((B.map e) j).val = _
    rw [Basis.map_apply]
    exact LinearEquiv.coe_ofEq_apply _ _
  have hg (j : J) : (new (.inl j)).val = ((old j).val,0) :=
    (hv _).trans (higherAppendBasis_old212 f c _ old fresh j)
  refine ⟨new,higherPlainAppend_onto211 f c hf,hg,?_⟩
  rintro (j|j)
  · obtain ⟨a,w,ha⟩ := hold j
    refine ⟨fun i => Option.elim i 0 a,w,?_⟩
    rw [hg,ha]
    funext i
    cases i <;> simp [higherPhysicalRows207]
  · let a (i : I) := (if i=prev then 1 else 0) + if i=donor then (j:K) else 0
    refine ⟨fun i => Option.elim i 1 (fun l => -a l),eig j,?_⟩
    rw [hv]
    apply higherAppendBasis_new207
    intro i
    change (Pi.single prev (eig j) : I → V) i +
      (Pi.single donor (A (eig j)) : I → V) i = a i • eig j
    exact higherEigenCorrection207 A prev donor (eig j) j (hEig j) i

#print axioms higherOneBlockAllProducts212
end RectangularH3.FortyEight.SmallWide
