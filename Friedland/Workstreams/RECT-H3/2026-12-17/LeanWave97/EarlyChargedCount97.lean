import EarlyChargedChart97

/-! At each packet colour, the self coefficient is dead and j distinct
other labels are omitted. Use the physical complement, not anonymous
demand copies. -/
namespace RectangularH3.Packet.Overflow
noncomputable section
variable {p j : ℕ}

def omitAndSelf97 (i : Fin p) (a : Fin j ↪ Fin p) (h : i ∉ Set.range a) :
    Option (Fin j) ↪ Fin p :=
  ⟨fun t => t.elim i a, by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact (h ⟨y,he.symm⟩).elim
    | some x =>
      cases y with
      | none => exact (h ⟨x,he⟩).elim
      | some y => exact congrArg some (a.injective he)⟩

abbrev ChargedRoster97 (a : Fin p → Fin j ↪ Fin p)
    (h : ∀ i, i ∉ Set.range (a i)) :=
  Σ i : Fin p, ↥(Set.range (omitAndSelf97 i (a i) (h i)))ᶜ

instance chargedFibreFinite97 (i : Fin p) (a : Fin j ↪ Fin p) (h : i ∉ Set.range a) :
    Fintype ↥(Set.range (omitAndSelf97 i a h))ᶜ := Fintype.ofFinite _

def chargedPairs97 (a : Fin p → Fin j ↪ Fin p) (h : ∀ i, i ∉ Set.range (a i)) :
    ChargedRoster97 a h ↪ Fin p × Fin p :=
  ⟨fun u => (u.1,u.2.1), by
    rintro ⟨i,u⟩ ⟨k,v⟩ he
    have hi : i=k := congrArg Prod.fst he
    subst k
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd he))⟩

theorem charged_fibre_card97 (i : Fin p) (a : Fin j ↪ Fin p) (h : i ∉ Set.range a) :
    Fintype.card ↥(Set.range (omitAndSelf97 i a h))ᶜ = p-1-j := by
  classical
  let _ : Fintype (Set.range (omitAndSelf97 i a h)) := Fintype.ofFinite _
  rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_range,
    Fintype.card_option, Fintype.card_fin]
  omega

theorem charged_roster_card97 (a : Fin p → Fin j ↪ Fin p) (h : ∀ i, i ∉ Set.range (a i)) :
    Fintype.card (ChargedRoster97 a h) = p*(p-1-j) := by
  classical
  rw [Fintype.card_sigma]
  simp only [charged_fibre_card97, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

def exact_charged_trace97 (a : Fin p → Fin j ↪ Fin p) (h : ∀ i, i ∉ Set.range (a i)) :
    Fin (p*(p-1-j)) ↪ Fin p × Fin p :=
  (Fintype.equivFinOfCardEq (charged_roster_card97 a h)).symm.toEmbedding.trans
    (chargedPairs97 a h)

theorem exact_charged_unomitted97
    (a : Fin p → Fin j ↪ Fin p) (h : ∀ i, i ∉ Set.range (a i))
    (i : Fin (p*(p-1-j))) (q : Fin j) :
    (exact_charged_trace97 a h i).2 ≠ a (exact_charged_trace97 a h i).1 q := by
  let u := (Fintype.equivFinOfCardEq (charged_roster_card97 a h)).symm i
  intro he
  exact u.2.2 ⟨some q,he.symm⟩

theorem exact_charged_chart_budget97 {n k l : ℕ}
    (F : V97 p →ₗ[ℂ] V97 k) (R : V97 k →ₗ[ℂ] V97 p) (hR : ∀ v, F (R v)=v)
    (W : Fin p → V97 j →ₗ[ℂ] V97 p) (a : Fin p → Fin j ↪ Fin p)
    (hK : ∀ i u, F (W i u)=0) (hker : ∀ i u, F u=0 → ∃ t, u=W i t)
    (hW : ∀ i u q, W i u (a i q)=u q)
    (h : ∀ i, i ∉ Set.range (a i)) (hn : k*l+p*(p-1-j)≤n) :
    Chart (fun z : Raw n k l p → ℂ => Function.Surjective
      ((tests (chargedCoeff97 R W a (exact_charged_trace97 a h))).map
        (MvPolynomial.eval z)).mulVec) :=
  charged_exterior_chart97 F R hR W a hK hker hW (exact_charged_trace97 a h)
    (exact_charged_unomitted97 a h) hn

#print axioms exact_charged_chart_budget97
#print axioms charged_roster_card97
end
end RectangularH3.Packet.Overflow
