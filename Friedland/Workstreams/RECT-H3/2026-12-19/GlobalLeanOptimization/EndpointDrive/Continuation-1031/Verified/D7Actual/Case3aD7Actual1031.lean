import Case3aD7Chart1031
import OddSecondOverlap1000

namespace RectangularH3.Case3aD7
open Matrix AxisGraph Nodal Gale
noncomputable section

/-- The checked coefficients annihilate actual marked pair normals: this
reads the same original basis and genuine auxiliary star of each colour. -/
theorem chart_gale (hI : ∀ g : G, Function.Injective (scaled g).mulVec) : GaleDirect (labelMarks marks p rep) coeff
    (left p rep v w) (right p rep) := by
  intro f hAnn hRow t
  apply ann_zero_of_base v_injective (hAnn t)
  intro g
  let u : F g → ℂ := fun i => f (markAt g i) (rep g) none
  have hz (j : I) (hj : p (realMarks marks A j)=g) : f j (rep g) none=0 := by
    change p (.inl (marks j)) = g at hj
    rw [← hj, ← base_eq (i:=marks j) (hAnn j) (marks j)]
    exact mark_zero (i:=marks j) (hAnn j) _
  have sum_read (l : I → ℂ) :
      (∑ i, l (markAt g i) * u i) = ∑ j, l j * f j (rep g) none := by
    refine Fintype.sum_of_injective (markAt g) (mark_injective g) _ _ ?_ (fun _ => rfl)
    intro j hj
    have hm : ¬ ∃ i : F g, markAt g i=j := hj
    rw [hz j (mark_outside g j hm),mul_zero]
  have hU : (scaled g).mulVec u = 0 := by
    funext k
    let d := (row g k).1
    let j := (row g k).2
    change (∑ i, scaled g k i * u i) = 0
    by_cases hj : j.val=0
    · calc
        _ = (scale : ℂ) * ∑ i, coeff d (markAt g i) * u i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [scaled_read]
          simp only [show (row g k).2.val=0 from hj, if_true,mul_one,d]
          ring
        _ = 0 := by rw [sum_read, hRow d (rep g) none, mul_zero]
    · let j0 := slot g (secondSlot g j)
      let l (t : I) := coeff d t * weight p v w j0 (realMarks marks A t)
      have hhj : p j0 = g := slot_color g (secondSlot g j)
      have hread (t : I) :
          f t (read p rep j0).1 (read p rep j0).2 =
          weight p v w j0 (realMarks marks A t) * f t (rep g) none := by
        change f t (read p rep j0).1 (read p rep j0).2 =
          weight p v w j0 (.inl (marks t)) * f t (rep g) none
        simpa only [hhj] using read_eq (i:=marks t) v_injective (hAnn t) j0
      calc
        _ = (scale : ℂ) * ∑ i, l (markAt g i) * u i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [scaled_read]
          simp only [show (row g k).2.val≠0 from hj, if_false,l,d,j,j0]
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
  by_cases ht : p (realMarks marks A t)=g
  · exact hz t ht
  · obtain ⟨i,rfl⟩ : ∃ i : F g, markAt g i=t := by
      by_contra he
      exact ht (mark_outside g t he)
    exact congrFun hu i

theorem marked_gale (hI : ∀ g : G, Function.Injective (scaled g).mulVec) (e : I ↪ Fin 414) :
    ∃ x : Fin 414 → Fin 13 → ℂ, ∃ y : Fin 414 → Fin 36 → ℂ, GaleDirect e coeff x y := by
  have hcard : Fintype.card (Label p rep) = 414 := by
    have hc := label_card p rep rep_color
    norm_num only [Fintype.card_fin] at hc
    exact hc
  let eR : Fin 414 ≃ Label p rep := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcard.symm)
  let eA : Fin 13 ≃ Row A := Fintype.equivOfCardEq (by simp [Row,A])
  let marks' : I ↪ Fin 414 := ⟨eR.symm ∘ labelMarks marks p rep, eR.symm.injective.comp (labelMarks marks p rep).injective⟩
  have hh := Gale.gale_relabel eA (Equiv.refl B) eR (chart_gale hI)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair e marks' e.injective marks'.injective
  have h' : π.symm ∘ marks' = e := by funext i; exact π.symm_apply_eq.mpr (hπ i).symm
  have hπ' := Gale.gale_relabel (Equiv.refl (Fin 13)) (Equiv.refl (Fin 36)) π hh
  change ∃ x : Fin 414 → Fin 13 → ℂ, ∃ y : Fin 414 → Fin 36 → ℂ, GaleDirect e coeff x y
  change GaleDirect (π.symm ∘ marks') coeff _ _ at hπ'
  rw [h'] at hπ'
  exact ⟨_,_,hπ'⟩

/-- The 18 blocks share one list of literal pairs via the proven generic
Gale gluing. The three donor coefficients are the identity in each block. -/
theorem grid_13_36_360_of_scaled_1031 (hI : ∀ g : G, Function.Injective (scaled g).mulVec) : GridSpan 13 36 360 414 := by
  let eC : Fin 18 × O ≃ Fin 360 := finProdFinEquiv
  let eR : Fin 360 ⊕ (Σ _ : Fin 18, D) ≃ Fin 414 :=
    Fintype.equivOfCardEq (by simp [D])
  let eF (g : Fin 18) (t : I) : Fin 360 ⊕ (Σ _ : Fin 18,D) :=
    t.elim (fun i => .inr ⟨g,i⟩) (fun j => .inl (eC (g,j)))
  let eLabel (g : Fin 18) : I ↪ Fin 414 :=
    ⟨eR ∘ eF g, by
      intro t u h
      have hh := eR.injective h
      cases t <;> cases u <;> simp_all [eF, eC.injective.eq_iff]⟩
  let ownerW (l : Σ _ : Fin 18,D) (p : Fin 360) : ℂ :=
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
      have h' : (⟨g',i⟩ : Σ _ : Fin 18,D) ≠ ⟨g,j⟩ :=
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
#print axioms grid_13_36_360_of_scaled_1031
end
end RectangularH3.Case3aD7
