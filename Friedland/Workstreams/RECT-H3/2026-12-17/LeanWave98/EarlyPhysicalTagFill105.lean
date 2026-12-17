import EarlyFixedMiddleExterior104

namespace RectangularH3.EarlyTransport46
variable {r k e : ℕ}

/-- The third evaluation labels use the same split as the occupied and
new middle labels. Fillers are ordinary products, so their middle and
third labels are the same original exterior label. -/
def filledEvaluation105 (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (occupied : ∀ z, Fin (load z) → Fin r)
    (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r) (a : Fin e × Fin k) : Fin r :=
  let z := a.1
  let i := ((finSumFinEquiv : Fin (load z) ⊕ Fin (k-load z) ≃
    Fin (load z+(k-load z))).trans (finCongr (Nat.add_sub_of_le (cap z)))).symm a.2
  Sum.elim (occupied z) (fun j => fill ⟨z,j⟩) i

theorem filled_evaluation_legal105 (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (outside reserved : Finset (Fin r)) (hsub : reserved ⊆ outside)
    (occupied : ∀ z, Fin (load z) → Fin r)
    (hOcc : ∀ z j, occupied z j ∈ reserved)
    (hAlign : ∀ z z' j j', occupied z j = occupied z' j' → z = z')
    (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r)
    (hfill : ∀ j, fill j ∈ outside ∧ fill j ∉ reserved) :
    (∀ a p, filledEvaluation105 load cap occupied fill a =
      filledEvaluation105 load cap occupied fill p → a.1 = p.1) ∧
    (∀ a, filledEvaluation105 load cap occupied fill a ∈ outside) := by
  let split (z : Fin e) : Fin k ≃ Fin (load z) ⊕ Fin (k-load z) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (cap z)))).symm
  constructor
  · rintro ⟨z,i⟩ ⟨z',i'⟩ hd
    change Sum.elim (occupied z) (fun j => fill ⟨z,j⟩) (split z i) =
      Sum.elim (occupied z') (fun j => fill ⟨z',j⟩) (split z' i') at hd
    generalize split z i = u at hd
    generalize split z' i' = v at hd
    rcases u with j|j <;> rcases v with j'|j'
    · exact hAlign z z' j j' hd
    · change occupied z j = fill ⟨z',j'⟩ at hd
      exact ((hfill ⟨z',j'⟩).2 (hd ▸ hOcc z j)).elim
    · change fill ⟨z,j⟩ = occupied z' j' at hd
      exact ((hfill ⟨z,j⟩).2 (hd.symm ▸ hOcc z' j')).elim
    · exact congrArg Sigma.fst (fill.injective hd)
  · rintro ⟨z,i⟩
    change Sum.elim (occupied z) (fun j => fill ⟨z,j⟩) (split z i) ∈ outside
    generalize split z i = u
    rcases u with j|j
    · exact hsub (hOcc z j)
    · exact (hfill ⟨z,j⟩).1

#print axioms filled_evaluation_legal105
end RectangularH3.EarlyTransport46
