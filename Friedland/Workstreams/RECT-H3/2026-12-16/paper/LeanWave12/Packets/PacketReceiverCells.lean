import PacketOverflowExterior

namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial

noncomputable section
variable {P : Type*} {k e n s : ℕ}

abbrev Labels (M : P → ℕ) := Σ p, Fin (M p)
abbrev Edges (M : P → ℕ) := Σ p, Fin (M p) × Fin (M p)

def left {M : P → ℕ} (h : Edges M) : Labels M := ⟨h.1,h.2.1⟩
def right {M : P → ℕ} (h : Edges M) : Labels M := ⟨h.1,h.2.2⟩

/-- Active edges in independent middle axes; third axes are allowed to
repeat between packets, but not inside any packet. -/
def edgeCoord (M : P → ℕ)
    (y : Labels M ↪ Fin k) (h : ∀ p, M p≤e) : Edges M ↪ Fin k × Fin e where
  toFun j := (y (left j),Fin.castLE (h j.1) j.2.2)
  inj' := by
    rintro ⟨p,i,j⟩ ⟨q,u,v⟩ h'
    have hp := y.injective (congrArg Prod.fst h')
    have h₀ := congrArg Sigma.fst hp
    change p=q at h₀
    subst q
    have hi : i=u := by simpa [left] using hp
    have hj : j=v := Fin.ext (congrArg (fun p => p.2.val) h')
    simp [hi,hj]

/-- Enough unused ordinary labels allows *every* cell not reserved by
the actual selected packet edges, not just a prescribed terminal interval. -/
theorem complement_labels (E : Fin s ↪ Fin k × Fin e) (hn : k*e ≤ s+n) :
    Nonempty ({x : Fin k × Fin e // x ∉ Set.range E} ↪ Fin n) := by
  classical
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range E),Fintype.card_fin,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_range E,Fintype.card_fin]
  omega

end
#print axioms complement_labels
end RectangularH3.Packet.VariableReceiver
