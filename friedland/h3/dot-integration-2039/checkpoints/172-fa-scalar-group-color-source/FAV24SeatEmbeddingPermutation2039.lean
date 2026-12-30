import FAV24PacketIndices2039

namespace RectangularH3.FA2039S
noncomputable section

/-- Exact alternative to conservative padded margin: an actual
integer seat injection for a whole original packet is induced by a
permutation of the standard padded seats. Only finite complement choices
are involved; no new geometric row or rank is added. -/
theorem seatEmbeddingPermutation2039 {p ell : ℕ} (fit : p≤ell)
    (standard desired : Fin p↪Fin ell) :
    ∃pi : Equiv.Perm (Fin ell),∀u,pi.symm (standard u)=desired u := by
  let k := ell-p
  have cnt : k+p=ell := Nat.sub_add_cancel fit
  obtain ⟨A,hA⟩ := extend_selection2039 cnt standard
  obtain ⟨B,hB⟩ := extend_selection2039 cnt desired
  refine ⟨B.symm.trans A,?_⟩
  intro u
  change B (A.symm (standard u))=desired u
  rw [←hA u,Equiv.symm_apply_apply,hB]

#print axioms seatEmbeddingPermutation2039
end
end RectangularH3.FA2039S
