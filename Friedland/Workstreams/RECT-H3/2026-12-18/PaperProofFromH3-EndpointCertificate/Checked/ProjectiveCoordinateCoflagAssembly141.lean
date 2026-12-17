import ProjectiveCoordinateWitness141

/-! Actual CONTACT_FLAG on an independently witnessed concrete record
open, under only the numerical defect/long-axis gates and usual
outside-cell capacity. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Nonempty I] [Nonempty A] [Nonempty B]

omit [Nonempty I] [Nonempty A] [Nonempty B] in
private theorem coordinateOutsideEmbedding141 (i : I) (a : A) (b : B)
    (h : Fintype.card I-1 ≤ (Fintype.card A-1)*(Fintype.card B-1)) :
    Nonempty ({j : I // j≠i} ↪ {p : A × B // p.1≠a ∧ p.2≠b}) := by
  classical
  let e : {p : A × B // p.1≠a ∧ p.2≠b} ≃ ({x : A // x≠a} × {y : B // y≠b}) :=
    { toFun := fun p => (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)
      invFun := fun p => ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
      left_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
      right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl }
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_congr e,Fintype.card_prod,
    Fintype.card_subtype_compl (fun x : A => x=a),Fintype.card_subtype_eq,
    Fintype.card_subtype_compl (fun y : B => y=b),Fintype.card_subtype_eq,
    Fintype.card_subtype_compl (fun j : I => j=i),Fintype.card_subtype_eq]
  exact h

theorem actual_coflag_coordinates_record_open141
    (d : ℕ) (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (hLong : Fintype.card A+Fintype.card B < Fintype.card C+2)
    (hDef : d+2*Fintype.card I < Fintype.card (I × Arms139 A B C))
    (hOutside : Fintype.card I-1 ≤ (Fintype.card A-1)*(Fintype.card B-1))
    (Ptest : MarkedState141 K I A B C → Prop) (hPtest : PolyOpenTest141 Ptest)
    (b : MarkedState141 K I A B C) (hb : b.good d) (hPb : Ptest b) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ Ptest a ∧
    let R := actualRadialSpan139 a.x a.y
    let T := fun i : I => (LinearMap.range
      (markerTest140 (a.x i) (a.y i)).transpose.mulVecLin).map R.mkQ
    let S := (actualPairContactSum139 a.x a.y a.z a.f).map R.mkQ
    let Pflat := (pairSupportPerp139 a.f).map R.mkQ
    let Z := S.dualAnnihilator
    let P := Pflat.dualAnnihilator
    let B_i := fun i : I => T i ⊓ Pflat
    P ≤ Z ∧
      ((conormalMatrix139 a.f).rank < Fintype.card C → P = Z) ∧
      (∀ i : I, T i ⊓ S = B_i i) ∧
      ∀ i : I, finrank K ((Z ⊓ (T i).dualAnnihilator) :
        Submodule K (Module.Dual K ((A × B → K) ⧸ R))) +
        (finrank K (T i) - finrank K (B_i i)) = finrank K Z := by
  classical
  let S := MarkedState141 K I A B C
  let r := Fintype.card I
  let L := Fintype.card A+Fintype.card B-2
  have hAB : 2≤Fintype.card A+Fintype.card B := by
    have hA : 0<Fintype.card A := Fintype.card_pos
    have hB : 0<Fintype.card B := Fintype.card_pos
    omega
  have hWitness (i : I) : ∃ s : S, r≤(radialReadout141 s).rank ∧
      r+L≤(augmentedPairMatrix141 s i).rank := by
    obtain ⟨e⟩ := coordinateOutsideEmbedding141 i (Classical.choice ‹Nonempty A›)
      (Classical.choice ‹Nonempty B›) hOutside
    obtain ⟨s,hr,ha⟩ := actual_coordinate_witness141 (K:=K) (C:=C) _ _ _ e
    exact ⟨s,hr,by dsimp [r,L]; omega⟩
  let Q : Unit ⊕ I → S → Prop := Sum.elim (fun _ s => r≤(radialReadout141 s).rank)
    (fun i s => r+L≤(augmentedPairMatrix141 s i).rank)
  have hOpen (j : Unit⊕I) : PolyOpenTest141 (Q j) := by
    cases j with
    | inl j => exact actual_radial_rank_open141 r
    | inr i => exact actual_augmented_pair_rank_open141 i (r+L)
  have hQ (j : Unit⊕I) : ∃ s : S, s.good d ∧ Q j s := by
    cases j with
    | inl j =>
      obtain ⟨s,hr,_⟩ := hWitness (Classical.choice ‹Nonempty I›)
      exact actual_rank_d_promote_marks_open141 d hRank b hb _ (hOpen (.inl j)) s hr
    | inr i =>
      obtain ⟨s,_,ha⟩ := hWitness i
      exact actual_rank_d_promote_marks_open141 d hRank b hb _ (hOpen (.inr i)) s ha
  obtain ⟨s,hs,hAll⟩ := actual_max_rank_open_join_finset141
    Finset.univ Q d hRank b hb (fun j _ => hOpen j) (fun j _ => hQ j)
  have hRadS : Fintype.card I ≤ (radialReadout141 s).rank :=
    hAll (.inl ()) (Finset.mem_univ _)
  have hAugS (i : I) : r+L ≤ (augmentedPairMatrix141 s i).rank :=
    hAll (.inr i) (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := actual_stack_witness_from_pair_chart141 s d hs hDef hRadS
    (fun i => by have h := hAugS i; dsimp [r,L] at h; omega)
  exact actual_coflag_on_witnessed_record_open141 d hRank hLong Ptest hPtest b hb hPb
    ⟨s,hs,hRadS⟩ ⟨i,s,hs,hi⟩

#print axioms actual_coflag_coordinates_record_open141
end
end RectangularH3.Projective
