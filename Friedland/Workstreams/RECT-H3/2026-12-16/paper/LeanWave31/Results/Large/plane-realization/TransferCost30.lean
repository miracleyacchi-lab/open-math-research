import ContactPlane30

/-! Preserve the full local quotient cost under the same equivariant
    graph as the selected lifts. In particular the cost need not be
    estimated afresh from a small retained subset at each owner. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r N H ρ w M : ℕ}

def CostCap30 (x : Marks25 r a b → ℂ) (S : Submodule ℂ (Fin b → Fin a → ℂ))
    (w : ℕ) : Prop :=
  ∀ i, finrank ℂ ((LinearMap.range (pairMap28 x i)).map S.mkQ) ≤ w

theorem true_cost_cap30 (hr : r ≤ a*b) (hw : a+b ≤ w+M+2)
    (hM : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ i, M ≤ finrank ℂ (localPlane30 z i))) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      CostCap30 (z ∘ Sum.inl) (trueSpace28 z) w) := by
  apply (hM.and (lift_open28 (radial_independent28 hr))).mono
  rintro z ⟨hm,hi⟩ i
  have h := local_cost30 z i (hi.ne_zero _) (hm i)
  omega

theorem transfer_cost30 (hr : r ≤ a*b)
    (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (hg : Contact.Generic (trueContacts28 a b c H ρ out t))
    (hw : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      CostCap30 (z ∘ Sum.inl) (trueSpace28 z) w)) :
    ∃ F : Fin b × Fin a → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ,
      StableSpace28 out F ∧ Contact.Generic (fun x => PointContacts28 H ρ out t F x ∧
        CostCap30 x (LinearMap.ker (sectionMap28 x F)) w) := by
  classical
  obtain ⟨F,hF⟩ := true_equations28 r a b c
  have hf : Contact.Generic (fun x : Marks25 r a b → ℂ =>
      ∀ g : outsideGroup28 out, g ≠ 1 → x ∘ action28 out a b g ≠ x) := by
    apply (radial_independent28 hr).mono
    intro z hi g h he
    apply h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply hi.injective
    change Radial25 (z ∘ action28 out a b g) i = Radial25 z i
    rw [he]
  have hall := ((hg.and hw).and hF).and (Contact.generic_forall fun g : outsideGroup28 out =>
    OneSided.generic_reindex (moveTriples28 a b c g.val) _ hF)
  obtain ⟨A,hA,he⟩ := generic_graph28 (action28 out a b) (thirdAction28 out c) rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) hf hall
  let F' := fun i j k => bind₁ (Sum.elim X A) (F i j k)
  refine ⟨F',?_,?_⟩
  · intro g
    apply hA.mono
    intro x hx
    unfold F'
    rw [graph_section28,graph_section28,he]
    change LinearMap.ker (sectionMap28 (graphValue28 A x ∘ moveTriples28 a b c g.val) F) ≤ _
    rw [hx.1.2,hx.2 g]
    exact true_stable28 (graphValue28 A x) g.val
  · apply hA.mono
    intro x hx
    unfold PointContacts28 F'
    rw [graph_section28,hx.1.2]
    exact ⟨⟨hx.1.1.1.1,true_radial28 (graphValue28 A x),hx.1.1.1.2⟩,hx.1.1.2⟩

#print axioms true_cost_cap30
#print axioms transfer_cost30
end
end RectangularH3.FortyEight
