import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.MatchingCaseThree

variable {k U V W : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]

/-- Two surjective edge maps can be solved for the same donor: exactly the
sum-of-kernels condition supplies the needed simultaneous correction. -/
theorem two_receivers (L : U →ₗ[k] V) (R : U →ₗ[k] W)
    (hL : Function.Surjective L) (hR : Function.Surjective R)
    (hs : L.ker ⊔ R.ker = ⊤) :
    Function.Surjective (L.prod R) := by
  rintro ⟨v,w⟩
  obtain ⟨u,hu⟩ := hL v
  obtain ⟨x,hx⟩ := hR w
  have h : x-u ∈ L.ker ⊔ R.ker := by rw [hs]; exact Submodule.mem_top
  obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp h
  have hL0 : L p = 0 := hp
  have hR0 : R q = 0 := hq
  have he : u+p = x-q := by
    rw [eq_sub_iff_add_eq]
    rw [add_assoc,hpq]
    abel
  refine ⟨u+p,Prod.ext ?_ ?_⟩
  · change L (u+p) = v
    rw [map_add,hu,hL0,add_zero]
  · change R (u+p) = w
    rw [he,map_sub,hx,hR0,sub_zero]

/-- In the zero-excess two-edge case the radial quotient is exact: no
additional donor relations are relied on and no independent edge columns
are inserted by hypothesis. -/
theorem two_receivers_radial
    (L : U →ₗ[k] V) (R : U →ₗ[k] W) (P : Submodule k U)
    (hL : Function.Surjective L) (hR : Function.Surjective R)
    (hs : L.ker ⊔ R.ker = ⊤) (hi : P = L.ker ⊓ R.ker) :
    ∃ T : (U ⧸ P) →ₗ[k] V × W, Function.Bijective T ∧
      ∀ x, T (P.mkQ x) = (L x,R x) := by
  have hk : P = (L.prod R).ker := by
    rw [hi]
    ext x
    change (L x = 0 ∧ R x = 0) ↔ (L x,R x) = (0,0)
    exact ⟨fun ⟨hx,hy⟩ => Prod.ext hx hy,
      fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  let T := P.liftQ (L.prod R) hk.le
  refine ⟨T,⟨?_,?_⟩,fun _ => rfl⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.ker_liftQ_eq_bot]
    exact hk.symm.le
  · intro y
    obtain ⟨x,hx⟩ := two_receivers L R hL hR hs y
    exact ⟨P.mkQ x,hx⟩

#print axioms two_receivers
#print axioms two_receivers_radial
end RectangularH3.MatchingCaseThree
