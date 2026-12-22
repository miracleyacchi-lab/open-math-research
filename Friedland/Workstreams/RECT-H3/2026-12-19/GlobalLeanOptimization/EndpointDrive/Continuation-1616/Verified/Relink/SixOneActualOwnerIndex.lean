import SixOneActualRemovedLabels
namespace RectangularH3.FirstAxes.SixOne

theorem actualD1Owner_card {k s : ℕ} (hk : 9 ≤ k) (g : Fin 6) :
    d1ActualK k s g + d1ActualM k s g = 3*k+s := by
  have h : d1ActualK k s g ≤ 3*k+s := by
    unfold d1ActualK d1EvenK
    split_ifs <;> omega
  unfold d1ActualM
  omega

noncomputable def actualD1OwnerIndex {k s : ℕ} (hk : 9 ≤ k) (g : Fin 6) :
    Fin (d1ActualK k s g) ⊕ Fin (d1ActualM k s g) ≃ Fin (3*k+s) :=
  finSumFinEquiv.trans (finCongr (actualD1Owner_card hk g))

noncomputable def actualD1OwnerRow {k s : ℕ} (hk : 9 ≤ k) (g : Fin 6)
    (r : Fin (d1ActualK k s g)) : Fin (3*k+s) :=
  actualD1OwnerIndex hk g (Sum.inl r)

noncomputable def actualD1OwnerMarkPos {k s : ℕ} (hk : 9 ≤ k) (d : ActualD1Label k s) :
    Fin (3*k+s) := actualD1OwnerIndex hk d.1 (Sum.inr d.2)

theorem actualD1OwnerMarkPos_ne_row {k s : ℕ} (hk : 9 ≤ k) (g : Fin 6)
    (l : Fin (d1ActualM k s g)) (i : Fin (d1ActualK k s g)) :
    actualD1OwnerMarkPos hk ⟨g,l⟩ ≠ actualD1OwnerRow hk g i := by
  intro h
  have he := (actualD1OwnerIndex hk g).injective h
  cases he

theorem actualD1OwnerNeighbor_pos_ne {k s : ℕ} (hk : 9 ≤ k) (d : ActualD1Label k s)
    (j : ActualD1Neighbor k s d) :
    actualD1OwnerMarkPos hk (actualD1Neighbor k s d j) ≠ actualD1OwnerMarkPos hk d := by
  intro h
  have he := Sum.inr.inj ((actualD1OwnerIndex hk d.1).injective h)
  exact actualD1Neighbor_ne k s d j (by
    change (⟨d.1,actualD1OmitEquiv k s d (some j)⟩ : ActualD1Label k s) = d
    exact Sigma.ext rfl (heq_of_eq he))

end RectangularH3.FirstAxes.SixOne
