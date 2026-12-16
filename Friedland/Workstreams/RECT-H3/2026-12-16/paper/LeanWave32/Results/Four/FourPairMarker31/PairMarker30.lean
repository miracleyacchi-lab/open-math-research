import PairOffset30

/-! Reversed moment coordinates for the m−δ regular labels. Keeping
only the complement of the D distinct omitted positions leaves b−δ
coordinates, and any omitted regular label can be recovered. -/
namespace RectangularH3.Four.Bins.PairData
noncomputable section
open scoped BigOperators Classical
variable {k l m D δ : ℕ} (H : PairData k l m D δ)
def marker (j : Fin D) : Fin (m-δ) := ⟨_,H.lead_bound j⟩

theorem marker_val (j : Fin D) : (H.marker j).val = lead m l D δ j.val := rfl

theorem marker_inj : Function.Injective H.marker := by
  intro i j h
  have he := congrArg Fin.val h
  rw [marker_val,marker_val] at he
  rcases lt_trichotomy i j with ha|ha|ha
  · have h_aux0 := H.gap_marker ha
    have h_aux1 := H.first_incr j.val
    omega
  · exact ha
  · have h_aux2 := H.gap_marker ha
    have h_aux3 := H.first_incr i.val
    omega

abbrev Seat := (Set.range H.marker)ᶜ

theorem seat_card : Fintype.card H.Seat + δ = k+D+1 := by
  classical
  have hh := Fintype.card_subtype_compl (fun i => i∈Set.range H.marker)
  change Fintype.card H.Seat = Fintype.card (Fin (m-δ)) -
    Fintype.card (Set.range H.marker) at hh
  rw [Set.card_range_of_injective H.marker_inj,Fintype.card_fin,Fintype.card_fin] at hh
  have h_aux4 := H.hm
  have h_aux5 := H.hd'
  omega

def middle (t : Fin (m-δ) → ℂ) (i : Fin (m-δ)) (s : H.Seat) := col t i s.val

variable (t : Fin (m-δ) → ℂ) (hi : Function.Injective t)
include hi

theorem middle_dual (p q : H.Seat) :
    ∑ i, row t p.val i * H.middle t i q = if q=p then 1 else 0 := by
  simp only [middle,row_col t hi,Subtype.val_inj]

theorem zero_rows (j : Fin D) :
    ∑ i, row t (H.marker j) i • H.middle t i = 0 := by
  funext p
  have hn : p.val ≠ H.marker j := fun he => p.property ⟨j,he.symm⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,middle,row_col t hi,
    if_neg hn,Pi.zero_apply]

theorem spans : Submodule.span ℂ (Set.range (H.middle t))=⊤ := by
  classical
  let L := Submodule.span ℂ (Set.range (H.middle t))
  apply top_unique
  intro y _
  have hs : ∑ p, y p • ∑ i, row t p.val i • H.middle t i = y := by
    funext q
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,H.middle_dual t hi]
    simp
  rw [←hs]
  refine L.sum_mem (fun p _ => L.smul_mem _ (L.sum_mem (fun i _ => L.smul_mem _ ?_)))
  exact Submodule.subset_span ⟨i,rfl⟩

theorem erased (hn : ∀ i, t i ≠ 0) (i : Fin (m-δ)) :
    Submodule.span ℂ (H.middle t '' ({i}ᶜ : Set (Fin (m-δ))))=⊤ := by
  classical
  let L := Submodule.span ℂ (H.middle t '' ({i}ᶜ : Set (Fin (m-δ))))
  rw [←H.spans t hi]
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  have hne (x : Fin (m-δ)) (h : x ≠ i) : H.middle t x ∈ L :=
    Submodule.subset_span ⟨x,h,rfl⟩
  by_cases h : x=i
  · subst x
    let j : Fin D := ⟨0,by have h_aux6 := H.hd;have h_aux7 := H.hd';omega⟩
    have he := H.zero_rows t hi j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
    have hm : (∑ r ∈ Finset.univ.erase i, row t (H.marker j) r • H.middle t r) ∈ L :=
      L.sum_mem (fun r hr =>
      L.smul_mem (row t (H.marker j) r) (hne r (Finset.mem_erase.mp hr).1))
    have hx : row t (H.marker j) i • H.middle t i ∈ L := by
      rw [eq_neg_of_add_eq_zero_left he]
      exact L.neg_mem hm
    exact (L.smul_mem_iff (show row t (H.marker j) i≠0 from pow_ne_zero _ (hn i))).mp hx
  · exact hne x h

#print axioms marker_inj
#print axioms seat_card
#print axioms zero_rows
#print axioms spans
#print axioms erased
end
end RectangularH3.Four.Bins.PairData
