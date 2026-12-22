import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

namespace RectangularH3.SharedSpine
open Module LinearMap

theorem fixedP_reference_split
    {K V D : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (P : V →ₗ[K] D) (hP : Function.Surjective P) :
    ∃ e : V ≃ₗ[K] (ker P × D), ∀ v, (e v).2 = P v := by
  obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hP)
  have hss (z : D) : P (s z) = z := LinearMap.congr_fun hs z
  let t : V →ₗ[K] ker P :=
    (LinearMap.id - s.comp P).codRestrict (ker P) (fun v => by
      change P (v - s (P v)) = 0
      rw [map_sub,hss,sub_self])
  let L := t.prod P
  have hi : Function.Injective L := by
    intro a b h
    have h₂ : P a = P b := congrArg Prod.snd h
    have h₁ : a - s (P a) = b - s (P b) := congrArg (fun z : ker P × D => z.1.val) h
    rw [h₂] at h₁
    exact sub_left_inj.mp h₁
  have hs' : Function.Surjective L := by
    rintro ⟨v,d⟩
    refine ⟨v.val+s d,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change v.val + s d - s (P (v.val + s d)) = v.val
      rw [map_add,mem_ker.mp v.property,hss,zero_add,add_sub_cancel_right]
    · change P (v.val + s d) = d
      rw [map_add,mem_ker.mp v.property,hss,zero_add]
  exact ⟨LinearEquiv.ofBijective L ⟨hi,hs'⟩, fun _ => rfl⟩

/-- Every actual surjective P is in the domain-change orbit of the literal
last-coordinate shift projection P₀. -/
theorem fixedP_reference_domain_change
    {K V D : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D]
    (P₀ P : V →ₗ[K] D) (h₀ : Function.Surjective P₀) (h : Function.Surjective P) :
    ∃ e : V ≃ₗ[K] V, P₀.comp e.toLinearMap = P := by
  have hA := LinearMap.finrank_range_add_finrank_ker P₀
  have hB := LinearMap.finrank_range_add_finrank_ker P
  rw [range_eq_top.mpr h₀,finrank_top] at hA
  rw [range_eq_top.mpr h,finrank_top] at hB
  have hc : finrank K (ker P) = finrank K (ker P₀) := by omega
  obtain ⟨e₀,he₀⟩ := fixedP_reference_split P₀ h₀
  obtain ⟨e,he⟩ := fixedP_reference_split P h
  let t := (LinearEquiv.ofFinrankEq (ker P) (ker P₀) hc).prodCongr (LinearEquiv.refl K D)
  let F := e.trans (t.trans e₀.symm)
  refine ⟨F,LinearMap.ext fun v => ?_⟩
  change P₀ (F v) = P v
  rw [← he₀,← he]
  change (e₀ (e₀.symm (t (e v)))).2 = (e v).2
  rw [e₀.apply_symm_apply]
  rfl

/-- The original fixed-P rank reference is obtained by conjugating the actual
first component of a rectangular shift, not by varying P. -/
theorem fixedP_reference_same_pencil_rank
    {K V D I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D]
    (P₀ P : V →ₗ[K] D) (h₀ : Function.Surjective P₀) (h : Function.Surjective P)
    (A₀ : V →ₗ[K] V) (lam : I → K)
    (hshift : ∀ i, Function.Injective (fun v => (A₀ v - lam i • v,P₀ v))) :
    ∃ A : V →ₗ[K] V, ∀ i, Function.Injective (fun v => (A v - lam i • v,P v)) := by
  obtain ⟨e,he⟩ := fixedP_reference_domain_change P₀ P h₀ h
  let A := e.symm.toLinearMap.comp (A₀.comp e.toLinearMap)
  refine ⟨A,?_⟩
  intro i v w hvw
  apply e.injective
  apply hshift i
  apply Prod.ext
  · have hw := congrArg (fun x : V × D => e x.1) hvw
    simpa [A,map_sub,map_smul] using hw
  · have hp := congrArg Prod.snd hvw
    change P v = P w at hp
    rw [← he] at hp
    exact hp
#print axioms fixedP_reference_same_pencil_rank
end RectangularH3.SharedSpine
