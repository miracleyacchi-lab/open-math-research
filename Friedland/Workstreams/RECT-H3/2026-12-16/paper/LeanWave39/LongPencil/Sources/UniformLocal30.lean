import LocalSections30

/-! The dimension M of the larger tangent intersection is uniform.
    True motion witnesses give M >= m, never conversely. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r d H m : ℕ}

theorem move_local30 (i j : Fin r)
    (hi : Contact.Generic (LocalMotion30 (a := a) (b := b) (c := c) d i)) :
    Contact.Generic (LocalMotion30 (a := a) (b := b) (c := c) d j) := by
  classical
  let τ := Equiv.swap i j
  have hτ : τ i = j := Equiv.swap_apply_left i j
  rw [← hτ]
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hi).mono
  rintro z ⟨u,hu,hli⟩
  have he (l) : component28 z (τ i) (u l ∘ moveVel28 a b c τ.symm) =
      component28 (z ∘ moveTriples28 a b c τ) i (u l) := by
    funext x y
    simp [component28,pairMap28,moveVel28,moveTriples28]
  refine ⟨fun l => u l ∘ moveVel28 a b c τ.symm,?_,?_⟩
  · intro l
    rw [he]
    exact true_stable28 z τ (hu l)
  · simp_rw [he]
    rw [move_radials29] at hli
    exact hli

theorem local_witness30 (hr : r ≤ a*b) (i : Fin r)
    (hd : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      d ≤ finrank ℂ (localPlane30 z i))) :
    ∃ w : SectionList30 r a b c d, Contact.Generic (LocalWitness30 i w) := by
  obtain ⟨F,hF⟩ := true_equations28 r a b c
  obtain ⟨z,⟨⟨hz,hf⟩,hR⟩,hm⟩ :=
    (((hd.and hF).and (lift_open28 (radial_independent28 hr))).and
      (max_rank28 (localEq30 F i))).nonempty
  exact local_sections30 F i hF z hf hm hR hz

theorem uniform_local30 (h0 : 0 < r) (hr : r ≤ a*b)
    (hd : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = r + H ∧ ∀ i, finrank ℂ (motion29 z i) = m)) :
    ∃ M, m ≤ M ∧ M ≤ H ∧ M+2 ≤ a+b ∧ Contact.Generic
      (fun z : TripleMarks28 r a b c → ℂ => ∀ i, finrank ℂ (localPlane30 z i) = M) := by
  classical
  let P := fun d => ∃ i : Fin r, Contact.Generic (LocalMotion30 (a := a) (b := b) (c := c) d i)
  let M := Nat.findGreatest P H
  let i₀ : Fin r := ⟨0,h0⟩
  have hp : P 0 := ⟨i₀,hd.mono fun z _ => (local_rank30 z i₀).mpr (Nat.zero_le _)⟩
  obtain ⟨i,hi⟩ := (show P M from Nat.findGreatest_spec (Nat.zero_le H) hp)
  obtain ⟨F,hF⟩ := true_equations28 r a b c
  have hgood := (hd.and (lift_open28 (radial_independent28 hr))).and hF
  have hall : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ j, finrank ℂ (localPlane30 z j) = M) := by
    apply Contact.generic_forall
    intro j
    apply ((hgood.and (max_rank28 (localEq30 F j))).and (move_local30 i j hi)).mono
    rintro z ⟨⟨⟨⟨hz,hR⟩,hf⟩,hmax⟩,hj⟩
    refine le_antisymm ?_ ((local_rank30 z j).mp hj)
    obtain ⟨w,hw⟩ := local_sections30 F j hF z hf hmax hR le_rfl
    have hj' : P (finrank ℂ (localPlane30 z j)) :=
      ⟨j,hw.mono fun x hx => ⟨localValue30 w x,hx⟩⟩
    exact Nat.le_findGreatest (local_bounds30 z hR hz.1 j).2 hj'
  obtain ⟨z,⟨⟨⟨hz,hm⟩,hR⟩,_⟩,hM⟩ := (hgood.and hall).nonempty
  have h1 := (local_bounds30 z hR hz i₀).1
  rw [hm,hM] at h1
  have h2 := local_cost30 z i₀ (hR.ne_zero _) (hM i₀).ge
  exact ⟨M,h1,Nat.findGreatest_le H,by omega,hall⟩

#print axioms move_local30
#print axioms local_witness30
#print axioms uniform_local30
end
end RectangularH3.FortyEight
