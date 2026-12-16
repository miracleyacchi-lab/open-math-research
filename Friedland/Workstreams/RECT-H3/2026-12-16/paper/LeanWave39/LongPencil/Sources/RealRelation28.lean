import JacobianDefect28
import SelectedRadials28

/-! The normalized relation is from the actual kernel and at least one
    pair tangent is genuinely nonradial. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem nonradial_relation28 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hk : 2*r < finrank ℂ (jacKernel28 z)) :
    ∃ (u : Vel28 r a b c → ℂ) (i : Fin r), u ∈ jacKernel28 z ∧
      component28 z i u ∉ Submodule.span ℂ {Radial25 (z ∘ Sum.inl) i} := by
  classical
  have hp (i) : ∃ (x : Fin a) (y : Fin b), Radial25 (z ∘ Sum.inl) i y x ≠ 0 := by
    by_contra! h
    exact hr.ne_zero i (funext fun y => funext fun x => h x y)
  choose x y hxy using hp
  let f : (Vel28 r a b c → ℂ) →ₗ[ℂ] ((Fin r → ℂ) × (Fin r → ℂ)) :=
    (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inl (x i)))).prod
      (LinearMap.pi (fun i => LinearMap.proj (i,Sum.inr (Sum.inl (y i)))))
  let A := f.domRestrict (jacKernel28 z)
  by_contra! h
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨u,hu⟩ hv
    have he : f u = 0 := LinearMap.mem_ker.mp hv
    have hpair (i) := pair_zero28 z i (x i) (y i) (hxy i) u (h u i hu)
      (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i)
    have hz := third_zero28 z hr u hu (fun i => (hpair i).1) (fun i => (hpair i).2)
    change (⟨u,hu⟩ : jacKernel28 z) = 0
    apply Subtype.ext
    funext s
    rcases s with ⟨i,k|j|l⟩
    · exact (hpair i).1 k
    · exact (hpair i).2 j
    · exact hz i l
  have hbound := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at hbound
  omega

theorem actual_relation28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∃ (u : Vel28 (expected a b c) a b c → ℂ) (i : Fin (expected a b c)),
        u ∈ jacKernel28 z ∧
        component28 z i u ∉ Submodule.span ℂ {Radial25 (z ∘ Sum.inl) i}) := by
  obtain ⟨q,hq,hf⟩ := radial_independent28 (expected_pos_lt_product hs).2.le
  refine ⟨rename Sum.inl q,?_,?_⟩
  · intro he
    exact hq ((rename_injective _ Sum.inl_injective) (by simpa using he))
  · intro z hz
    apply nonradial_relation28 z _ (actual_defect28 hs hfail z)
    apply hf
    simpa only [eval_rename] using hz

#print axioms nonradial_relation28
#print axioms actual_relation28
end
end RectangularH3.FortyEight
