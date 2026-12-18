import SplitSuccessorUnits162
import SplitOneDonor162

namespace RectangularH3.SmallWide.Split170
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split162
noncomputable section

variable {b s t m : ℕ}

/-- Prescribe actual rows of the successor owner and retain its *literal*
adjugate-cleared quotient. Only the head-ordering bijection changes;
its ordered free-coordinate embedding is exactly preserved. -/
theorem place_successor_literal_chart {I : Type*} [Finite I]
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (disj : ∀ i j, outPart E i≠outPart D j)
    (raw : I ↪ Fin s) (seat : I ↪ Fin (b-t)) :
    ∃ E' : Fin s ⊕ Fin (b-s) ≃ Fin b,
      (∀ j,outPart E' j=outPart E j) ∧
      ∀ i, vecMul (coordHead (b:=b) (s:=s) E' (raw i))
        (literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D))=axis (seat i) := by
  classical
  have hf (i : I) : ∃ k : Fin s,E (.inl k)=outPart D (seat i) := by
    obtain ⟨x,hx⟩ := E.surjective (outPart D (seat i))
    rcases x with x|x
    · exact ⟨x,hx⟩
    · exact False.elim (disj x (seat i) hx)
  choose f hf using hf
  have hfi : Function.Injective f := by
    intro i j h
    apply seat.injective
    apply (outPart D).injective
    rw [← hf i,← hf j,h]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair raw f raw.injective hfi
  let E' := (Equiv.sumCongr p (Equiv.refl (Fin (b-s)))).trans E
  refine ⟨E',fun _ => rfl,?_⟩
  intro i
  rw [coordHead_read (b:=b) (s:=t)]
  funext j
  change axis (E (.inl (p (raw i)))) (outPart D j)=axis (seat i) j
  rw [hp,hf]
  simp [axis,(outPart D).injective.eq_iff]

/-- The two adjugate-cleared quotients are jointly onto while the
routing seed is fixed, ordinary completion rows are free, and the
specified successor rows stay genuine rows of the chosen physical head.

The output comprises the normalized receiver directions of the three
actual banks, all at one configuration. No successor row has been
moved into the free-completion bank. -/
theorem nested_axes_with_reserved_successor
    {J O I : Type*} [Fintype J] [Finite I]
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (disj : ∀ i j,outPart E i≠outPart D j)
    (raw : I ↪ Fin s)
    (seed : Matrix (Fin m) (Fin (b-s)) ℂ)
    (coeff : Matrix (Fin m) (Fin (b-s)) ℂ→J→Fin m→ℂ)
    (hc : LinearIndependent ℂ (coeff seed))
    (slots : J ⊕ (O ⊕ I) ≃ Fin (b-t)) :
    ∃ (E' : Fin s ⊕ Fin (b-s) ≃ Fin b)
      (Y : Matrix (Fin m) (Fin b) ℂ) (ordinary : O→Fin b→ℂ),
      let H := literalHeadQuotient (b:=b) (s:=s) E' (coordHead (b:=b) (s:=s) E')
      let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
      (∀ j,outPart E' j=outPart E j) ∧
      Y*H=seed ∧
      (∀ j,vecMul (vecMul (coeff (Y*H) j) Y) F=axis (slots (.inl j))) ∧
      (∀ j,vecMul (ordinary j) F=axis (slots (.inr (.inl j)))) ∧
      (∀ j,vecMul (coordHead (b:=b) (s:=s) E' (raw j)) F=axis (slots (.inr (.inr j)))) := by
  let seat : I ↪ Fin (b-t) := ⟨fun i => slots (.inr (.inr i)),
    fun _ _ h => Sum.inr.inj (Sum.inr.inj (slots.injective h))⟩
  obtain ⟨E',he,hRes⟩ := place_successor_literal_chart E D disj raw seat
  have hdisj (i : Fin (b-s)) (j : Fin (b-t)) : outPart E' i≠outPart D j := by
    rw [he]
    exact disj i j
  let H := literalHeadQuotient (b:=b) (s:=s) E' (coordHead (b:=b) (s:=s) E')
  let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
  obtain ⟨Y,O,hY,hJ,hO⟩ := one_donor_projected_axes H F
    (two_coordinate_quotients_onto (b:=b) (s:=s) (t:=t) E' D hdisj) seed coeff hc slots
  exact ⟨E',Y,O ∘ Sum.inl,he,hY,hJ,fun j => hO (.inl j),hRes⟩

#print axioms place_successor_literal_chart
#print axioms nested_axes_with_reserved_successor
end
end RectangularH3.SmallWide.Split170
