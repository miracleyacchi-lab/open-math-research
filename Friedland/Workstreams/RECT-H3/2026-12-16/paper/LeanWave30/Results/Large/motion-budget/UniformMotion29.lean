import MotionRank29

/-! The effective local rank m of the genuine projected Jacobian
    relations is constant on a common open, simultaneously at every
    label. No motion is chosen before taking this common open. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b c r d H : ℕ}

theorem move_radials29 (z : TripleMarks28 r a b c → ℂ) (τ : Equiv.Perm (Fin r)) :
    radialSpan28 (z ∘ moveTriples28 a b c τ) = radialSpan28 z := by
  have he : Radial25 ((z ∘ moveTriples28 a b c τ) ∘ Sum.inl) =
      Radial25 (z ∘ Sum.inl) ∘ τ := rfl
  unfold radialSpan28
  rw [he, Set.range_comp, τ.surjective.range_eq, Set.image_univ]

theorem move_full29 (i j : Fin r)
    (hi : Contact.Generic (FullMotion29 (a := a) (b := b) (c := c) d i)) :
    Contact.Generic (FullMotion29 (a := a) (b := b) (c := c) d j) := by
  classical
  let τ := Equiv.swap i j
  have hτ : τ i = j := Equiv.swap_apply_left i j
  rw [← hτ]
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hi).mono
  rintro z ⟨u,hu,hli⟩
  refine ⟨fun l => u l ∘ moveVel28 a b c τ.symm,fun l => move_jac28 z τ _ (hu l),?_⟩
  have he (l) : component28 z (τ i) (u l ∘ moveVel28 a b c τ.symm) =
      component28 (z ∘ moveTriples28 a b c τ) i (u l) := by
    funext x y
    simp [component28,pairMap28,moveVel28,moveTriples28]
  simp_rw [he]
  rw [move_radials29] at hli
  exact hli

theorem rank_cap29 (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hd : finrank ℂ (trueSpace28 z) = r + H) (i : Fin r) :
    finrank ℂ (motion29 z i) ≤ H := by
  have le : motion29 z i ≤ (trueSpace28 z).map (radialSpan28 z).mkQ :=
    Submodule.map_mono ((le_iSup (fun l =>
      (jacKernel28 z).map (component28 z l)) i).trans le_sup_right)
  have h := Submodule.finrank_mono le
  have hR : finrank ℂ (radialSpan28 z) = r := by
    unfold radialSpan28
    rw [finrank_span_eq_card hr,Fintype.card_fin]
  have he := quotient_above28 (trueSpace28 z) (radialSpan28 z) le_sup_left
  omega

theorem uniform_motion29 (h0 : 0 < r) (hr : r ≤ a*b)
    (hd : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = r + H)) :
    ∃ m ≤ H, Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ i, finrank ℂ (motion29 z i) = m) := by
  classical
  let P := fun d => ∃ i : Fin r, Contact.Generic (FullMotion29 (a := a) (b := b) (c := c) d i)
  let m := Nat.findGreatest P H
  have hp : P 0 := by
    let i : Fin r := ⟨0,h0⟩
    exact ⟨i,hd.mono fun z _ => (full_iff_rank29 z i).mpr (Nat.zero_le _)⟩
  obtain ⟨i,hi⟩ := (show P m from Nat.findGreatest_spec (Nat.zero_le H) hp)
  refine ⟨m,Nat.findGreatest_le H, Contact.generic_forall ?_⟩
  intro j
  apply (((hd.and (max_rank28 (jac28 r a b c))).and
    (lift_open28 (radial_independent28 hr))).and (move_full29 i j hi)).mono
  rintro z ⟨⟨⟨hz,hm⟩,hR⟩,hj⟩
  refine le_antisymm ?_ ((full_iff_rank29 z j).mp hj)
  have hmj : P (finrank ℂ (motion29 z j)) := ⟨j,full_open29 z j hm hR le_rfl⟩
  exact Nat.le_findGreatest (rank_cap29 z hR hz j) hmj

#print axioms move_radials29
#print axioms move_full29
#print axioms rank_cap29
#print axioms uniform_motion29
end
end RectangularH3.FortyEight
