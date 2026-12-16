import ContactFresh

namespace RectangularH3.Contact
open Module
variable {K A B V : Type*} [Field K] [Fintype A] [Fintype B]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def conormalEval (F : Submodule K (Module.Dual K V)) (v : V) : F →ₗ[K] K where
  toFun f := f.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional K V] in
theorem conormalEval_surjective {F : Submodule K (Module.Dual K V)} {v : V}
    (f : F) (hf : f.val v ≠ 0) : Function.Surjective (conormalEval F v) := by
  intro t
  refine ⟨(t / f.val v) • f,?_⟩
  change (t / f.val v) * f.val v = t
  exact div_mul_cancel₀ _ hf

/-- All prescribed nonzero conormal spaces lose exactly one dimension
after adjoining one fresh product. -/
theorem generic_conormal_cut {I : Type*} [Fintype I]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (F : I → Submodule K (Module.Dual K V)) (hF : ∀ i, F i ≠ ⊥) :
    Generic (fun z => ∀ i,
      finrank K (LinearMap.ker (conormalEval (F i) (Q (freshProduct z)))) + 1 =
        finrank K (F i)) := by
  apply generic_forall
  intro i
  obtain ⟨f,hf,hfn⟩ : ∃ f ∈ F i, f ≠ 0 := by
    by_contra! hn
    exact hF i ((Submodule.eq_bot_iff _).mpr hn)
  have hn : f.comp Q ≠ 0 := by
    intro he
    apply hfn
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hQ v
    exact DFunLike.congr_fun he x
  apply (generic_fresh_nonzero (f.comp Q) hn).mono
  intro z hz
  let L := conormalEval (F i) (Q (freshProduct z))
  have hs := conormalEval_surjective (v := Q (freshProduct z)) ⟨f,hf⟩ hz
  have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := F i) (V₂ := K) L
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,add_comm] at he
  exact he

#print axioms generic_conormal_cut
end RectangularH3.Contact
