import SecondCoreRankOne88
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.SecondCore87
open scoped BigOperators
variable {K Y D J : Type*} [Field K] [Fintype J]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

def coreLinear89 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y) :
    (Y × Y × (J → Y)) →ₗ[K] Y × D where
  toFun q := manyCore88 A P C q.1 q.2.1 q.2.2
  map_add' q t := by
    simp only [manyCore88, Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      Finset.sum_add_distrib]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' f q := by
    simp [manyCore88, Finset.smul_sum, smul_add]

def coreLift89 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y) :
    (LinearMap.ker P × (J → Y)) →ₗ[K] (Y × Y × (J → Y)) where
  toFun q := (-(q.1 : Y) - ∑ j, (C j (q.2 j) - A (q.2 j)),
    (q.1 : Y) - ∑ j, q.2 j, q.2)
  map_add' q t := by
    apply Prod.ext
    · change -((q.1:Y)+(t.1:Y)) - (∑ j, (C j (q.2 j+t.2 j) - A (q.2 j+t.2 j))) = _
      have hsum : (∑ j, (C j (q.2 j+t.2 j) - A (q.2 j+t.2 j))) =
          (∑ j, (C j (q.2 j) - A (q.2 j))) + ∑ j, (C j (t.2 j) - A (t.2 j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_add]
        abel
      rw [hsum]
      simp only [Prod.fst_add]
      abel
    · apply Prod.ext
      · change (q.1:Y)+(t.1:Y) - (∑ j, (q.2 j+t.2 j)) = _
        simp only [Prod.snd_add,Prod.fst_add,Finset.sum_add_distrib]
        abel
      · rfl
  map_smul' f q := by
    simp [Finset.smul_sum,smul_sub]

noncomputable def coreEquiv89 (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y)
    (agree : ∀ v : Y, P v = 0 → A v = v) :
    (LinearMap.ker P × (J → Y)) ≃ₗ[K] LinearMap.ker (coreLinear89 A P C) := by
  let H := (coreLift89 A P C).codRestrict (LinearMap.ker (coreLinear89 A P C)) (by
    intro q
    apply (many_core_kernel88 A P C agree _ _ _).2
    exact ⟨q.1,rfl,rfl⟩)
  refine LinearEquiv.ofBijective H ⟨?_,?_⟩
  · intro q t he
    have ht := congrArg Subtype.val he
    have hx : q.2=t.2 := congrArg (fun v : Y × Y × (J → Y) => v.2.2) ht
    have hv : (q.1:Y) - (∑ j,q.2 j) = (t.1:Y) - (∑ j,t.2 j) :=
      congrArg (fun v : Y × Y × (J → Y) => v.2.1) ht
    rw [hx] at hv
    have hq := congrArg (fun z : Y => z + ∑ j, t.2 j) hv
    exact Prod.ext (Subtype.ext (by simpa only [sub_add_cancel] using hq)) hx
  · intro q
    obtain ⟨w,hv,hu⟩ := (many_core_kernel88 A P C agree _ _ _).1 q.property
    refine ⟨(w,q.val.2.2),Subtype.ext ?_⟩
    exact Prod.ext hu.symm (Prod.ext hv.symm rfl)

/-- Finite owner indices from the pair-kernel basis and the separate
eigenbases of the remaining rows. -/
noncomputable def coreBasis89 {V : Type*} {E : J → Type*}
    (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (C : J → Y →ₗ[K] Y)
    (agree : ∀ v : Y, P v = 0 → A v = v)
    (p : Module.Basis V K (LinearMap.ker P)) (b : ∀ j, Module.Basis (E j) K Y) :
    Module.Basis (V ⊕ (Σ j, E j)) K (LinearMap.ker (coreLinear89 A P C)) :=
  (p.prod (Pi.basis b)).map (coreEquiv89 A P C agree)

#print axioms coreBasis89
end RectangularH3.SecondCore87
