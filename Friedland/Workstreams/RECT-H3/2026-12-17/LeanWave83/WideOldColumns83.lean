import WideOldRank82

/-! Literal coordinate columns of an owner batch, with one reserved
replacement slot and no second copy of the shared center radial. -/
namespace RectangularH3.FortyEight.Wide67
open Module
noncomputable section
variable {a b c r s : ℕ} {ι : Type} [Fintype ι]

def ownerArm83 (z : TripleMarks28 r a b c → ℂ) (o : Fin r)
    (d : Fin a ⊕ Fin b) : Pair31 a b :=
  d.elim
    (fun k => fun j l => z (.inl (o,.inr j)) * (Pi.single k 1 : Fin a → ℂ) l)
    (fun j => fun l k => (Pi.single j 1 : Fin b → ℂ) l * z (.inl (o,.inl k)))

def fixedColumns83 (z : TripleMarks28 r a b c → ℂ) (t : Fin s ↪ Fin r)
    (ordinary : ι → Pair31 a b) (bridge : Pair31 a b) :
    (Fin s × (Fin a ⊕ Fin b)) ⊕ (ι ⊕ Unit) → Pair31 a b :=
  Sum.elim (fun p => ownerArm83 z (t p.1) p.2)
    (Sum.elim ordinary (fun _ => bridge))

omit [Fintype ι] in
theorem fixedColumns_le83 (z : TripleMarks28 r a b c → ℂ) (t : Fin s ↪ Fin r)
    (ordinary : ι → Pair31 a b) (bridge : Pair31 a b) :
    Submodule.span ℂ (Set.range (fixedColumns83 z t ordinary bridge)) ≤
      fixedSpan82 z t ordinary bridge := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,d⟩|u,rfl⟩
  · apply Submodule.mem_sup_left
    apply batch_contains33 z t i
    rcases d with k|j
    · refine ⟨(Pi.single k 1,0),?_⟩
      funext l m
      simp [pairMap28,ownerArm83,fixedColumns83]
    · refine ⟨(0,Pi.single j 1),?_⟩
      funext l m
      simp [pairMap28,ownerArm83,fixedColumns83]
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨u,rfl⟩)

theorem fixedColumns_bound83 (z : TripleMarks28 r a b c → ℂ) (t : Fin s ↪ Fin r)
    (hx : LinearIndependent ℂ (xMark28 z ∘ t))
    (ordinary : ι → Pair31 a b) (bridge : Pair31 a b) :
    finrank ℂ (Submodule.span ℂ (Set.range (fixedColumns83 z t ordinary bridge))) + s*s ≤
      s*(a+b) + Fintype.card ι + 1 :=
  fixedSpan_bound82 z t hx ordinary bridge _ (fixedColumns_le83 z t ordinary bridge)

#print axioms fixedColumns_le83
#print axioms fixedColumns_bound83
end
end RectangularH3.FortyEight.Wide67
