import CoreFanGradedTensor359

/-! Assemble a grade from the actual prefix contact planes and actual
outside planes. Basis representatives of the quotient are chosen from
their union, without presuming a direct sum of the outside planes. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct

theorem fan_weighted_grade_from_planes375
    {K V S P O : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S))
    (Jp : P → Submodule K S) (Jo : O → Submodule K S)
    (U : O → Submodule K V) (d : ℕ)
    (hU : ∀ o, d≤finrank K (U o))
    (hSpan : (⨆ p, Jp p) ⊔ (⨆ o, Jo o) = ⊤)
    (hPre : ∀ (p : P) (v : V) (y : Jp p), v ⊗ₜ[K] (y:S) ∈ M)
    (hOut : ∀ (o : O) (v : U o) (y : Jo o), (v:V) ⊗ₜ[K] (y:S) ∈ M) :
    let D := ⨆ p, Jp p
    finrank K V*finrank K D+d*finrank K (S ⧸ D)≤finrank K M := by
  classical
  let D := ⨆ p, Jp p
  let Q := S ⧸ D
  have hSpan' : (⨆ o, (Jo o).map D.mkQ) = ⊤ := by
    have h := congrArg (fun W : Submodule K S => W.map D.mkQ) hSpan
    change (D ⊔ (⨆ o, Jo o)).map D.mkQ = _ at h
    rw [Submodule.map_sup,show D.map D.mkQ = ⊥ by simp,bot_sup_eq,
      Submodule.map_iSup,Submodule.map_top,LinearMap.range_eq_top.mpr D.mkQ_surjective] at h
    exact h
  let X : Set Q := {x | ∃ o, x ∈ (Jo o).map D.mkQ}
  have hX : Submodule.span K X = ⊤ := by
    apply top_unique
    rw [← hSpan']
    exact iSup_le fun i x hx => Submodule.subset_span ⟨i,hx⟩
  have hBasis := Submodule.exists_fun_fin_finrank_span_eq K X
  rw [hX,finrank_top] at hBasis
  obtain ⟨b,hb,hspan,hi⟩ := hBasis
  let B : Module.Basis (Fin (finrank K Q)) K Q := Module.Basis.mk hi (by rw [hspan])
  have hr (i : Fin (finrank K Q)) : ∃ o, ∃ y : Jo o, D.mkQ (y:S)=B i := by
    obtain ⟨o,y,hy,he⟩ := hb i
    exact ⟨o,⟨y,hy⟩,he.trans (Module.Basis.mk_apply hi _ i).symm⟩
  choose o y hy using hr
  apply fan_grade_tensor_lower359 D M B (fun i => (y i:S)) hy (fun i => U (o i)) d
    (fun i => hU (o i)) ?_ (fun i v => hOut (o i) v (y i))
  intro v z
  let g := (TensorProduct.mk K V S v)
  have hD : D≤M.comap g :=
    iSup_le fun p y hy => hPre p v ⟨y,hy⟩
  exact hD z.property

#print axioms fan_weighted_grade_from_planes375
end RectangularH3.FortyEight.SmallWide
