import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Card

namespace RectangularH3.Paper
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

def planeGraph78 (f : U →ₗ[K] V) : U →ₗ[K] (U × V) := LinearMap.id.prod f

theorem planeGraph_injective78 (f : U →ₗ[K] V) : Function.Injective (planeGraph78 f) := by
  intro x y h
  exact congrArg Prod.fst h

/-- Every plane whose chart projection is bijective is the graph of a unique
map. The choice of a valid pivot chart is a separate claim. -/
theorem planeGraph_of_pivot78 (P : Submodule K (U × V))
    (h : Function.Bijective ((LinearMap.fst K U V).comp P.subtype)) :
    ∃! f : U →ₗ[K] V, LinearMap.range (planeGraph78 f) = P := by
  let B := LinearEquiv.ofBijective ((LinearMap.fst K U V).comp P.subtype) h
  let f := (LinearMap.snd K U V).comp (P.subtype.comp B.symm.toLinearMap)
  have hfst (u : U) : (B.symm u : U × V).1 = u := B.apply_symm_apply u
  have he (u : U) : planeGraph78 f u = (B.symm u : U × V) :=
    Prod.ext (hfst u).symm rfl
  refine ⟨f, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨u,rfl⟩
      rw [he]
      exact (B.symm u).property
    · intro hz
      let z' : P := ⟨z,hz⟩
      exact ⟨B z', (he (B z')).trans (congrArg Subtype.val (B.symm_apply_apply z'))⟩
  · intro g hg
    ext u
    have hgmem : planeGraph78 g u ∈ P := hg ▸ LinearMap.mem_range_self _ _
    let q : P := ⟨planeGraph78 g u,hgmem⟩
    have hq : B q = u := rfl
    have hh : q = B.symm u := by rw [← hq, B.symm_apply_apply]
    exact congrArg (fun z : P => z.val.2) hh

theorem graph_parameter_count78 (g w : ℕ) : Fintype.card (Fin w × Fin g)=g*w := by
  simp [Fintype.card_prod,Nat.mul_comm]

#print axioms planeGraph_of_pivot78
#print axioms graph_parameter_count78
end RectangularH3.Paper
