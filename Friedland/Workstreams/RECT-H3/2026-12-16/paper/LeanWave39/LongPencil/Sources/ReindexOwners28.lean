import OwnerMotion28

/-! Transport the already-exposed motion to any selected owner and
    prescribed other list. Distinct labels may use unrelated sections. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r s d p : ℕ}

theorem append_injective28 (i : Fin r) (e : Fin s ↪ Fin r) (h : i ∉ Set.range e) :
    Function.Injective (Sum.elim (fun _ : Unit => i) e) := by
  rintro (j|j) (k|k) he
  · exact congrArg Sum.inl (Subsingleton.elim j k)
  · exact False.elim (h ⟨k,he.symm⟩)
  · exact False.elim (h ⟨j,he⟩)
  · exact congrArg Sum.inr (e.injective he)

theorem owner_reindex28 (i j : Fin r) (e f : Fin s ↪ Fin r)
    (he : i ∉ Set.range e) (hf : j ∉ Set.range f)
    (hg : Contact.Generic (OwnerChoice28 (a := a) (b := b) (c := c) d i e)) :
    Contact.Generic (OwnerChoice28 (a := a) (b := b) (c := c) d j f) := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair _ _ (append_injective28 i e he)
    (append_injective28 j f hf)
  have hi : τ i = j := hτ (.inl ())
  have ht (l) : τ (e l) = f l := hτ (.inr l)
  subst j
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hg).mono
  rintro z ⟨u,hu,hi,hv⟩
  refine ⟨fun l => u l ∘ moveVel28 a b c τ.symm,fun l => move_jac28 z τ _ (hu l),?_,?_⟩
  · have ee (l) : component28 z (τ i) (u l ∘ moveVel28 a b c τ.symm) =
        component28 (z ∘ moveTriples28 a b c τ) i (u l) := by
      funext j k
      simp [component28,pairMap28,moveVel28,moveTriples28]
    simp_rw [ee]
    exact hi
  · have ey : yMark28 (z ∘ moveTriples28 a b c τ) ∘ e = yMark28 z ∘ f := by
      funext l j
      simp [yMark28,moveTriples28,ht]
    rw [ey] at hv
    have eu : (fun l j => (u l ∘ moveVel28 a b c τ.symm) (τ i,.inr (.inl j))) =
        (fun l j => u l (i,.inr (.inl j))) := by
      funext l j
      simp [moveVel28]
    rw [eu]
    exact hv

def others28 (t : Fin p ↪ Fin r) (i : Fin p) : Fin (p-1) ↪ Fin r :=
  (Fintype.equivFinOfCardEq (card_other28 i)).symm.toEmbedding.trans
    ((⟨Subtype.val,Subtype.val_injective⟩ : Other28 i ↪ Fin p).trans t)

theorem others_ne28 (t : Fin p ↪ Fin r) (i : Fin p) : t i ∉ Set.range (others28 t i) := by
  rintro ⟨l,h⟩
  let z := (Fintype.equivFinOfCardEq (card_other28 i)).symm l
  exact z.property (t.injective h)

theorem simultaneous_owners28 (hr : b ≤ r) (hb : p+d ≤ b) (hh : r ≤ a*b)
    (t : Fin p ↪ Fin r) (i : Fin r)
    (hg : Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i)) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ j, OwnerChoice28 d (t j) (others28 t j) z) := by
  apply Contact.generic_forall
  intro j
  obtain ⟨e,he,hc⟩ := expose_owner28 (s := p-1) hr (by have := j.isLt; omega) hh i hg
  exact owner_reindex28 i (t j) e (others28 t j) he (others_ne28 t j) hc

#print axioms owner_reindex28
#print axioms others_ne28
#print axioms simultaneous_owners28
end
end RectangularH3.FortyEight
