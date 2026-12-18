import ElevenConcreteQuotient

namespace RectangularH3.ElevenCore

open scoped BigOperators

theorem radial_quotient_dimension {m r : ℕ}
    (p : Fin r → Ambient m) (hp : LinearIndependent ℂ p) :
    Module.finrank ℂ (Ambient m ⧸ Submodule.span ℂ (Set.range p)) = 8*m-r := by
  classical
  have hspan : Module.finrank ℂ (Submodule.span ℂ (Set.range p)) = r := by
    simpa using hp.finrank_span_eq_card
  have hdim := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℂ (Set.range p))
  have hamb : Module.finrank ℂ (Ambient m) = 8*m := by
    simp [Ambient, Module.finrank_pi]
  omega

/-- Independence of the augmented family implies that the marked row
has zero intersection with the radial span. -/
theorem marked_quotient_injective {m r : ℕ}
    (p : Fin r → Ambient m) (i : Fin 6)
    (hp : LinearIndependent ℂ (Sum.elim p
      (fun j : Fin m => rowEmbedding m i (Pi.single j 1)))) :
    Function.Injective ((Submodule.span ℂ (Set.range p)).mkQ.comp
      (rowEmbedding m i)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hm : rowEmbedding m i v ∈ Submodule.span ℂ (Set.range p) :=
    Submodule.Quotient.mk_eq_zero.mp (LinearMap.mem_ker.mp hv)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have hrow : (∑ j : Fin m, v j • rowEmbedding m i (Pi.single j 1)) =
      rowEmbedding m i v := by
    rw [← map_sum]
    congr 1
    funext j
    simp [Pi.single_apply, Finset.sum_ite_eq']
  let f : Fin r ⊕ Fin m → ℂ := Sum.elim c (fun j => -v j)
  have hz : ∑ j, f j • Sum.elim p
      (fun k : Fin m => rowEmbedding m i (Pi.single k 1)) j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
    rw [hc, hrow]
    simp
  have hf := (Fintype.linearIndependent_iff.mp hp) f hz
  change v = 0
  funext j
  have hj := hf (Sum.inr j)
  simpa [f] using hj

#print axioms radial_quotient_dimension
#print axioms marked_quotient_injective

end RectangularH3.ElevenCore
