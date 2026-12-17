import WideRaw78

/-! Separate one owner's old raw coordinates from the remaining fixed
radials. The two axes at each fresh slot refer to the same real label. -/
namespace RectangularH3.FortyEight.Wide67
noncomputable section
variable {a b r : ℕ} {η : Type}

abbrev PriorCoordinates (a b : ℕ) (O : Finset (Fin r)) (η : Type) :=
  ({i : Fin r // i ∈ O} × (Fin a ⊕ Fin b)) ⊕ η

def priorEmbedding (O : Finset (Fin r)) :
    PriorCoordinates a b O η ↪ RawMarks a b r η :=
  ⟨Sum.elim (fun p => .inl (p.1.val,p.2)) Sum.inr, by
    intro x y h
    rcases x with ⟨i,t⟩|u <;> rcases y with ⟨j,s⟩|v
    · have hv : (i.val,t) = (j.val,s) := Sum.inl.inj h
      have hi : i.val = j.val := congrArg Prod.fst hv
      have ht : t = s := congrArg (fun p : Fin r × (Fin a ⊕ Fin b) => p.2) hv
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hi) ht)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)⟩

def fixedRemainder (C O : Finset (Fin r)) :
    Fin (C \ O).card ↪ Fin r :=
  ⟨fun j => ((Fintype.equivFinOfCardEq
    (Fintype.card_coe (C \ O))).symm j : {i : Fin r // i ∈ C \ O}).val,
    fun _ _ h => (Fintype.equivFinOfCardEq
      (Fintype.card_coe (C \ O))).symm.injective (Subtype.ext h)⟩

theorem fixedRemainder_mem (C O : Finset (Fin r)) (j : Fin (C \ O).card) :
    fixedRemainder C O j ∈ C ∧ fixedRemainder C O j ∉ O :=
  Finset.mem_sdiff.mp ((Fintype.equivFinOfCardEq (Fintype.card_coe (C \ O))).symm j).property

theorem fixedRemainder_clean (C O : Finset (Fin r))
    (u : PriorCoordinates a b O η) (j : Fin (C \ O).card)
    (t : Fin a ⊕ Fin b) :
    priorEmbedding O u ≠ (Sum.inl (fixedRemainder C O j,t) : RawMarks a b r η) := by
  rcases u with ⟨i,s⟩|u
  · intro h
    have he : (i.val,s) = (fixedRemainder C O j,t) := Sum.inl.inj h
    have hh : i.val = fixedRemainder C O j := congrArg Prod.fst he
    exact (fixedRemainder_mem C O j).2 (hh ▸ i.property)
  · intro h
    cases h

/-- Package a genuine label split; the polynomial rank proof remains
an explicit input, independent of the combinatorial cleanliness. -/
def scheduleOfFixed {I : Type} [Fintype I] (C O : Finset (Fin r)) (d : ℕ)
    (A : PairPolys a b I (PriorCoordinates a b O η))
    (hA : ∀ z, Module.finrank ℂ (oldSpace A z) ≤ d)
    (w : ∃ z, Module.finrank ℂ (oldSpace A z) = d)
    (cap : d + (C \ O).card ≤ a*b) : ActualSchedule a b r η :=
  { I := I
    σ := PriorCoordinates a b O η
    n := (C \ O).card
    d := d
    finite := inferInstance
    priorVars := priorEmbedding O
    labels := fixedRemainder C O
    clean := fixedRemainder_clean C O
    old := A
    bound := hA
    witness := w
    capacity := cap }

#print axioms fixedRemainder_mem
#print axioms fixedRemainder_clean
end
end RectangularH3.FortyEight.Wide67
