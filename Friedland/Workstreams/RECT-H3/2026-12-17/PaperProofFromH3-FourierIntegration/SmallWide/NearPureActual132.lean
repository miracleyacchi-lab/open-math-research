import NearExterior132
import EarlyPureCyclicAmbient98

/-! A shared actual witness for the zero-tail split plan. The same
moment middle rows are used at every receiver; only one nonempty
specialization of its third-coordinate chart is needed per receiver
by the existing checked ambient theorem. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.EarlyTransport46 RectangularH3.Packet
open scoped BigOperators
noncomputable section

variable {a b c r : ℕ}
variable {M : Fin a → ℕ} (roster : (Σ g, Fin (M g)) ≃ Fin r)
variable (next : Equiv.Perm (Fin a))

def extLabel (g : Fin a) (t : Fin r) : Prop :=
  t ∉ Set.range (cyclicThirdLabel97 roster next g)

theorem exterior_card (g : Fin a) (noFix : ∀ i, next i ≠ i) :
    Nat.card {t : Fin r // extLabel roster next g t} =
      r-(M g+M (next.symm g)) := by
  classical
  let h := cyclicThirdLabel97 roster next g
  have hi := cyclic_third_labels_inj97 roster next noFix g
  let S := Set.range h
  let T := ↥(Sᶜ : Set (Fin r))
  let _ : Fintype T := Fintype.ofFinite _
  let f : Fin (M g+M (next.symm g)) ⊕ T ≃ Fin r :=
    (Equiv.sumCongr (Equiv.ofInjective h hi) (Equiv.refl T)).trans (Equiv.Set.sumCompl S)
  have hc := Fintype.card_congr f
  simp only [Fintype.card_sum,Fintype.card_fin] at hc
  change Nat.card T = _
  rw [Nat.card_eq_fintype_card]
  omega

theorem ext_ne_own (g : Fin a) (i : Fin (M g)) {t : Fin r}
    (ht : extLabel roster next g t) : cyclicPivotLabel97 roster g i ≠ t := by
  intro he
  apply ht
  refine ⟨finSumFinEquiv (.inl i),?_⟩
  simpa only [cyclicThirdLabel97,Equiv.symm_apply_apply,Sum.elim_inl] using he

theorem ext_ne_head (g : Fin a) (i : Fin (M g+M (next.symm g))) {t : Fin r}
    (ht : extLabel roster next g t) : cyclicThirdLabel97 roster next g i ≠ t :=
  fun he => ht ⟨i,he⟩

variable (P : Fin a → Type*) [∀ g, Fintype (P g)]
variable (len : ∀ g, P g → ℕ)

abbrev SlotCount (g : Fin a) := c-(M g+M (next.symm g))
abbrev MidCount (g : Fin a) := b-M g

/-- From actual ticket incidence alone, produce the literal integer
grid witness by completing each receiver. The only geometric input
remaining is true provenance of the specified derivative rows; no
receiver ranks or simultaneous minors are assumed. -/
theorem grid_of_near_ticket_layout
    (noFix : ∀ g, next g ≠ g)
    (bm : ∀ g, M g ≤ b) (ct : ∀ g, M g+M (next.symm g) ≤ c)
    (full : ∀ g, b ≤ M g+M (next.symm g))
    (L : ∀ g, Layout (P g) (len g) r (SlotCount (c:=c) (M:=M) next g))
    (legal : ∀ g u, extLabel roster next g ((L g).label u))
    (cap : ∀ g h, (L g).load h ≤ MidCount (b:=b) (M:=M) g)
    (mass : ∀ g, SlotCount (c:=c) (M:=M) next g * MidCount (b:=b) (M:=M) g +
      Fintype.card (Σ p : P g, Fin (len g p)) ≤
      r-(M g+M (next.symm g)) + ∑ h, (L g).load h)
    (center : Fin r → ℂ) (order : Fin r → ℕ) (hord : Function.Injective order)
    (velocity : ListOf r a)
    (origin : ∀ (z : ListOf r c) g (t : (L g).Ticket),
      (L g).mid t = (L g).ev t ∨
        box (axis g) (fixedMomentMiddle98 r b ((L g).mid t)) (z ((L g).ev t)) ∈
          coreSpace (cyclicPivotFirst97 roster) (fixedMomentMiddle98 r b) z
            (cyclicPivotFull97 roster next) center order velocity) :
    GridSpan a b c r := by
  classical
  have h (g : Fin a) : Nonempty (Complete (L g) (extLabel roster next g) (b-M g)) := by
    refine completed_layout (L g) (extLabel roster next g) (legal g) _ (cap g) ?_
    have he := exterior_card roster next g noFix
    rw [Nat.card_eq_fintype_card] at he
    rw [he]
    exact mass g
  let A (g : Fin a) : Complete (L g) (extLabel roster next g) (b-M g) :=
    Classical.choice (h g)
  refine grid_of_pure_cyclic_ambient98 M roster next noFix bm ct full
    center order hord velocity (fun g => (A g).mid) (fun g => (A g).ev)
    (fun g => (A g).midInj) (fun g i q => ext_ne_own roster next g i ((A g).midExt q))
    (fun g i q => ext_ne_head roster next g i ((A g).evExt q)) (fun g => (A g).consistent) ?_
  intro z g q
  rcases (A g).from_ticket q with hh | ⟨t,hm,he⟩
  · exact Or.inl hh
  · rw [hm,he]
    exact origin z g t

#print axioms exterior_card
#print axioms grid_of_near_ticket_layout
end
end RectangularH3.SmallWide.Near132
