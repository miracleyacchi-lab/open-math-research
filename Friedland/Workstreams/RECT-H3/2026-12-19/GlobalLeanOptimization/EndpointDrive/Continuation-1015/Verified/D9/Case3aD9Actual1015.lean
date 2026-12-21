import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix AxisGraph Nodal Gale
noncomputable section

/-- The checked coefficients annihilate actual marked pair normals: this
reads the same original basis and genuine auxiliary star of each colour. -/
theorem chart_gale (hI : ∀ g : G, Function.Injective (scaled g).mulVec) : GaleDirect (labelMarks s p rep) coeff
    (left p rep v w) (right p rep) := by
  intro f hAnn hRow t
  apply ann_zero_of_base v_injective (hAnn t)
  intro g
  let u : F → ℂ := fun i => f (markAt g i) (rep g) none
  have hz (j : I) (hj : p (realMarks s A j)=g) : f j (rep g) none=0 := by
    change p (.inl (s j)) = g at hj
    rw [← hj, ← base_eq (i:=s j) (hAnn j) (s j)]
    exact mark_zero (i:=s j) (hAnn j) _
  have sum_read (l : I → ℂ) :
      (∑ i, l (markAt g i) * u i) = ∑ j, l j * f j (rep g) none := by
    refine Fintype.sum_of_injective (markAt g) (mark_injective g) _ _ ?_ (fun _ => rfl)
    intro j hj
    have hm : ¬ ∃ i : F, markAt g i=j := hj
    rw [hz j (mark_outside g j hm),mul_zero]
  have hU : (scaled g).mulVec u = 0 := by
    funext k
    let d := (row k).1
    let j := (row k).2
    change (∑ i, scaled g k i * u i) = 0
    by_cases hj : j.val=0
    · calc
        _ = (scale : ℂ) * ∑ i, coeff d (markAt g i) * u i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [scaled_read]
          simp only [show (row k).2.val=0 from hj, if_true,mul_one,d]
          ring
        _ = 0 := by rw [sum_read, hRow d (rep g) none, mul_zero]
    · let j0 := slot g (secondSlot j)
      let l (t : I) := coeff d t * weight p v w j0 (realMarks s A t)
      have hhj : p j0 = g := slot_color g (secondSlot j)
      have hread (t : I) :
          f t (read p rep j0).1 (read p rep j0).2 =
          weight p v w j0 (realMarks s A t) * f t (rep g) none := by
        change f t (read p rep j0).1 (read p rep j0).2 =
          weight p v w j0 (.inl (s t)) * f t (rep g) none
        simpa only [hhj] using read_eq (i:=s t) v_injective (hAnn t) j0
      calc
        _ = (scale : ℂ) * ∑ i, l (markAt g i) * u i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [scaled_read]
          simp only [show (row k).2.val≠0 from hj, if_false,l,d,j,j0]
          ring
        _ = 0 := by
          have hreadSum : (∑ t, l t * f t (rep g) none) = 0 := by
            calc
              _ = ∑ t, coeff d t * f t (read p rep j0).1 (read p rep j0).2 := by
                apply Finset.sum_congr rfl
                intro t _
                dsimp only [l]
                rw [mul_assoc,← hread]
              _ = 0 := hRow d (read p rep j0).1 (read p rep j0).2
          rw [sum_read,hreadSum,mul_zero]
  have hu : u=0 := hI g (by simpa only [Matrix.mulVec_zero] using hU)
  by_cases ht : p (realMarks s A t)=g
  · exact hz t ht
  · obtain ⟨i,rfl⟩ : ∃ i : F, markAt g i=t := by
      by_contra he
      exact ht (mark_outside g t he)
    exact congrFun hu i

theorem marked_gale (hI : ∀ g : G, Function.Injective (scaled g).mulVec) (e : I ↪ Fin 460) :
    ∃ x : Fin 460 → Fin 13 → ℂ, ∃ y : Fin 460 → Fin 40 → ℂ, GaleDirect e coeff x y := by
  have hcard : Fintype.card (Label p rep) = 460 := by
    have hc := label_card p rep rep_color
    norm_num only [Fintype.card_fin] at hc
    exact hc
  let eR : Fin 460 ≃ Label p rep := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcard.symm)
  let eA : Fin 13 ≃ Row A := Fintype.equivOfCardEq (by simp [Row,A])
  let s' : I ↪ Fin 460 := ⟨eR.symm ∘ labelMarks s p rep, eR.symm.injective.comp (labelMarks s p rep).injective⟩
  have hh := Gale.gale_relabel eA (Equiv.refl B) eR (chart_gale hI)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair e s' e.injective s'.injective
  have h' : π.symm ∘ s' = e := by funext i; exact π.symm_apply_eq.mpr (hπ i).symm
  have hπ' := Gale.gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 40)) π hh
  change ∃ x : Fin 460 → Fin 13 → ℂ, ∃ y : Fin 460 → Fin 40 → ℂ, GaleDirect e coeff x y
  change GaleDirect (π.symm ∘ s') coeff _ _ at hπ'
  rw [h'] at hπ'
  exact ⟨_,_,hπ'⟩

/-- The 23 blocks share one list of literal pairs via the proven generic
Gale gluing. The three donor coefficients are the identity in each block. -/
theorem grid_13_40_391_of_scaled_1015 (hI : ∀ g : G, Function.Injective (scaled g).mulVec) : GridSpan 13 40 391 460 := by
  let eC : Fin 23 × O ≃ Fin 391 := finProdFinEquiv
  let eR : Fin 391 ⊕ (Σ _ : Fin 23, D) ≃ Fin 460 :=
    Fintype.equivOfCardEq (by simp [D])
  let eF (g : Fin 23) (t : I) : Fin 391 ⊕ (Σ _ : Fin 23,D) :=
    t.elim (fun i => .inr ⟨g,i⟩) (fun j => .inl (eC (g,j)))
  let eLabel (g : Fin 23) : I ↪ Fin 460 :=
    ⟨eR ∘ eF g, by
      intro t u h
      have hh := eR.injective h
      cases t <;> cases u <;> simp_all [eF, eC.injective.eq_iff]⟩
  let ownerW (l : Σ _ : Fin 23,D) (p : Fin 391) : ℂ :=
    let t := eC.symm p
    if t.1=l.1 then coeff l.2 (.inr t.2) else 0
  refine Gale.grid_of_gale_blocks eR ownerW eLabel (fun _ => coeff)
    (fun g => marked_gale hI (eLabel g)) ?_ ?_ ?_
  · intro g j t
    rcases t with i|i
    · change ownerRelation eR ownerW ⟨g,j⟩ (eR (.inr ⟨g,i⟩)) = coeff j (.inl i)
      simp [ownerRelation,coeff_donor]
    · change ownerRelation eR ownerW ⟨g,j⟩ (eR (.inl (eC (g,i)))) = coeff j (.inr i)
      simp [ownerRelation,ownerW]
  · intro g j p hp
    obtain ⟨p,rfl⟩ := eR.surjective p
    rcases p with p|⟨g',i⟩
    · obtain ⟨⟨g',i⟩,rfl⟩ := eC.surjective p
      have h : g' ≠ g := by
        intro eq
        subst g'
        exact hp ⟨.inr i,rfl⟩
      simp [ownerRelation,ownerW,h]
    · have h : g' ≠ g := by
        intro eq
        subst g'
        exact hp ⟨.inl i,rfl⟩
      have h' : (⟨g',i⟩ : Σ _ : Fin 23,D) ≠ ⟨g,j⟩ :=
        fun eq => h (congrArg Sigma.fst eq)
      simp [ownerRelation,h']
  · intro p
    obtain ⟨p,rfl⟩ := eR.surjective p
    rcases p with p|⟨g,j⟩
    · obtain ⟨⟨g,j⟩,rfl⟩ := eC.surjective p
      exact ⟨g,.inr j,rfl⟩
    · exact ⟨g,.inl j,rfl⟩

#print axioms chart_gale
#print axioms marked_gale
#print axioms grid_13_40_391_of_scaled_1015
end
end RectangularH3.Case3aD9
