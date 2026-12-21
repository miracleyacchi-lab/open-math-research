import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

namespace RectangularH3.X2

open Module LinearMap
variable {k E V F : Type*} [Field k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup F] [Module k F] [FiniteDimensional k F]

/-- Choose an onto factor for two given onto maps to one fixed receiver
coordinate space. The chosen map preserves that exact quotient. -/
theorem onto_factor_same_target_0203 (q : E →ₗ[k] F) (p : V →ₗ[k] F)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hdim : finrank k V ≤ finrank k E) :
    ∃ Y : E →ₗ[k] V, Function.Surjective Y ∧ p.comp Y = q := by
  obtain ⟨a,ha⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨b,hb⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hae (x : F) : q (a x) = x := LinearMap.congr_fun ha x
  have hbe (x : F) : p (b x) = x := LinearMap.congr_fun hb x
  have hqD := q.finrank_range_add_finrank_ker
  have hpD := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq,finrank_top] at hqD
  rw [LinearMap.range_eq_top.mpr hp,finrank_top] at hpD
  have hK : finrank k p.ker ≤ finrank k q.ker := by omega
  obtain ⟨inj,hinj⟩ := finrank_le_iff_exists_linearMap.mp hK
  obtain ⟨g,hg⟩ := inj.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hgs : Function.Surjective g := by
    intro y
    exact ⟨inj y,LinearMap.congr_fun hg y⟩
  let pr : E →ₗ[k] q.ker := LinearMap.codRestrict q.ker
    (LinearMap.id - a.comp q) (fun x => by
      change q (x - a (q x)) = 0
      rw [map_sub,hae,sub_self])
  let Y : E →ₗ[k] V := b.comp q + p.ker.subtype.comp (g.comp pr)
  have hY (x : E) : Y x = b (q x) + (g (pr x) : V) := rfl
  have hZero (x : q.ker) : q x = 0 := x.property
  have hZero' (x : p.ker) : p x = 0 := x.property
  refine ⟨Y,?_,?_⟩
  · intro v
    let tail : p.ker := ⟨v-b (p v), by
      change p (v-b (p v)) = 0
      rw [map_sub,hbe,sub_self]⟩
    obtain ⟨u,hu⟩ := hgs tail
    let x : E := a (p v)+u
    have hxq : q x = p v := by
      change q (a (p v)+(u : E)) = _
      rw [map_add,hae,hZero,add_zero]
    have hpr : pr x = u := by
      apply Subtype.ext
      change x - a (q x) = (u : E)
      rw [hxq]
      dsimp only [x]
      abel
    refine ⟨x,?_⟩
    rw [hY,hxq,hpr,hu]
    change b (p v) + (v-b (p v)) = v
    abel
  · ext x
    change p (Y x) = q x
    rw [hY,map_add,hbe,hZero',add_zero]

/-- An arbitrary linear witness factors through a surjective physical
second realization, provided the source has the true dimension budget. -/
theorem surjective_refinement_0203 (f : E →ₗ[k] V)
    (hdim : finrank k V ≤ finrank k E) :
    ∃ Y : E →ₗ[k] V, Function.Surjective Y ∧
      ∃ C : V →ₗ[k] V, C.comp Y = f := by
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  have hps : Function.Surjective p := fun y => ⟨f.range.subtype y, LinearMap.congr_fun hp y⟩
  have hqs : Function.Surjective f.rangeRestrict :=
    LinearMap.range_eq_top.mp f.range_rangeRestrict
  obtain ⟨Y,hY,hYeq⟩ := onto_factor_same_target_0203 f.rangeRestrict p hqs hps hdim
  refine ⟨Y,hY,f.range.subtype.comp p,?_⟩
  ext x
  exact congrArg (fun u : f.range => (u : V)) (LinearMap.congr_fun hYeq x)

/-- If p is the real restriction on a fixed owner frame, q can be realized
on that very frame. This theorem does not assert adjacent intersection
constraints; they must be checked on the chosen frame separately. -/
theorem fixed_owner_frame_lift_0203 (q : E →ₗ[k] F) (p : V →ₗ[k] F)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (hsize : finrank k V = finrank k E) :
    ∃ ψ : E ≃ₗ[k] V, p.comp ψ.toLinearMap = q := by
  obtain ⟨Y,hY,hYeq⟩ := onto_factor_same_target_0203 q p hq hp hsize.le
  have hD := Y.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hY,finrank_top,hsize] at hD
  have hzer : finrank k Y.ker = 0 := by omega
  have hk : Y.ker = ⊥ := Submodule.finrank_eq_zero.mp hzer
  exact ⟨LinearEquiv.ofBijective Y ⟨LinearMap.ker_eq_bot.mp hk,hY⟩,hYeq⟩

end RectangularH3.X2
#print axioms RectangularH3.X2.onto_factor_same_target_0203
#print axioms RectangularH3.X2.surjective_refinement_0203
#print axioms RectangularH3.X2.fixed_owner_frame_lift_0203
