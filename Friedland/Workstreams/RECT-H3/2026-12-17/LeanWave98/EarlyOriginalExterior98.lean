import EarlyUnusedExterior98

/-! Receiver g has exactly R−M_g−M_{g−1} original exterior labels. The
two excluded blocks and the active packet evaluations are removed as
literal subsets of the original label roster. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section
variable {a : ℕ}

theorem cyclic_prev_ne98 (ha : 3 ≤ a) (g : Fin a) : (finRotate a).symm g ≠ g := by
  intro h
  have hr : finRotate a g = g :=
    (congrArg (finRotate a) h).symm.trans ((finRotate a).apply_symm_apply g)
  exact rotate_twice_ne ha g (by simp only [hr])

def receiverBlocked98 (M : Fin a → ℕ) (g : Fin a) (hne : (finRotate a).symm g ≠ g) :
    Fin (M g) ⊕ Fin (M ((finRotate a).symm g)) ↪ (Σ i, Fin (M i)) :=
  ⟨Sum.elim (fun t : Fin (M g) => (⟨g,t⟩ : Σ i, Fin (M i)))
    (fun t : Fin (M ((finRotate a).symm g)) => (⟨(finRotate a).symm g,t⟩ : Σ i, Fin (M i))), by
    intro x y he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    · exact (hne (congrArg Sigma.fst he).symm).elim
    · exact (hne (congrArg Sigma.fst he)).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

abbrev ReceiverExterior98 (M : Fin a → ℕ) (g : Fin a) (hne : (finRotate a).symm g ≠ g) :=
  ↥(Set.range (receiverBlocked98 M g hne))ᶜ

instance receiverExteriorFinite98 (M : Fin a → ℕ) (g : Fin a)
    (hne : (finRotate a).symm g ≠ g) : Fintype (ReceiverExterior98 M g hne) :=
  Fintype.ofFinite _

theorem original_exterior_card98 (M : Fin a → ℕ) (g : Fin a)
    (hne : (finRotate a).symm g ≠ g) :
    Fintype.card (ReceiverExterior98 M g hne) =
      (∑ i, M i)-M g-M ((finRotate a).symm g) := by
  classical
  let _ : Fintype (Set.range (receiverBlocked98 M g hne)) := Fintype.ofFinite _
  rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_sigma]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

def actualExteriorEvaluations98 {C : Type} (M : Fin a → ℕ) (Q : C → Fin a → ℕ)
    (route : (Σ g : Fin a, Σ c : C, Fin (Q c g)) ↪ (Σ i, Fin (M i)))
    (legal : ∀ u, (route u).1 ≠ u.1 ∧ finRotate a (route u).1 ≠ u.1)
    (g : Fin a) (hne : (finRotate a).symm g ≠ g) :
    (Σ c : C, Fin (Q c g)) ↪ ReceiverExterior98 M g hne :=
  ⟨fun u => ⟨route ⟨g,u⟩, by
    rintro ⟨q,hq⟩
    have hg := legal ⟨g,u⟩
    rcases q with q|q
    · exact hg.1 (congrArg Sigma.fst hq).symm
    · apply hg.2
      rw [← congrArg Sigma.fst hq]
      exact (finRotate a).apply_symm_apply g⟩,
    fun x y h => eq_of_heq (Sigma.mk.inj_iff.mp (route.injective (congrArg Subtype.val h))).2⟩

theorem physical_receiver_completion98 {C : Type} [Fintype C]
    (M : Fin a → ℕ) (Q : C → Fin a → ℕ) (j : C → ℕ)
    (route : (Σ g : Fin a, Σ c : C, Fin (Q c g)) ↪ (Σ i, Fin (M i)))
    (legal : ∀ u, (route u).1 ≠ u.1 ∧ finRotate a (route u).1 ≠ u.1)
    (g : Fin a) (hne : (finRotate a).symm g ≠ g) {e K : ℕ} (he : 0<e)
    (hload : (∑ c, (j c+1)*((Q c g+e-1)/e)) ≤ K)
    (hder : (K*e : ℤ) - ((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) ≤
      ∑ c, (j c * Q c g : ℕ)) :
    Nonempty (ExteriorFills98 (fun c => Q c g) j he K ↪
      ↥(Set.range (actualExteriorEvaluations98 M Q route legal g hne))ᶜ) := by
  apply original_exterior_fills98 _ _ _ _ hload (X := ∑ c, j c * Q c g) _ le_rfl
  rw [original_exterior_card98]
  have hcast : ((K*e : ℕ) : ℤ) = (K*e : ℤ) := Nat.cast_mul K e
  rw [← hcast] at hder
  omega

theorem third_gap_original_completion98 {C : Type} [Fintype C] (ha : 3 ≤ a)
    (M : Fin a → ℕ) (Q : C → Fin a → ℕ) (j : C → ℕ)
    (route : (Σ g : Fin a, Σ c : C, Fin (Q c g)) ↪ (Σ i, Fin (M i)))
    (legal : ∀ u, (route u).1 ≠ u.1 ∧ finRotate a (route u).1 ≠ u.1)
    (g : Fin a) {e K R : ℕ} (he : 0<e) (hR : (∑ i, M i)=R)
    (hload : (∑ c, (j c+1)*((Q c g+e-1)/e)) ≤ K)
    (hder : (K*e : ℤ) - (R-M g-M ((finRotate a).symm g) : ℕ) ≤
      ∑ c, (j c * Q c g : ℕ)) :
    Nonempty (ExteriorFills98 (fun c => Q c g) j he K ↪
      ↥(Set.range (actualExteriorEvaluations98 M Q route legal g (cyclic_prev_ne98 ha g)))ᶜ) :=
  physical_receiver_completion98 M Q j route legal g (cyclic_prev_ne98 ha g) he hload
    (by rwa [hR])

#print axioms third_gap_original_completion98
#print axioms cyclic_prev_ne98
#print axioms original_exterior_card98
#print axioms physical_receiver_completion98
end
end RectangularH3.EarlyTransport46
