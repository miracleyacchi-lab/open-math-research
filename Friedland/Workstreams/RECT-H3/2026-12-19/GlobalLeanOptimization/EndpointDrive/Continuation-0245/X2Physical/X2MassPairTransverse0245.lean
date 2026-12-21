import X2MassPairFrame0245

namespace RectangularH3.X2
open LinearMap Submodule Module
variable {k A B C : Type*} [Field k] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
private theorem mass_sign_nz_0245 (l : PairLabels0134 A B C) :
    (massSign0245 l : k) ≠ 0 := by
  rcases l with (a|b)
  · cases a <;> simp [massSign0245]
  · cases b <;> simp [massSign0245]

omit [Fintype A] in
private theorem mass_pair_subframe_injective_0245 (anchor : A ⊕ C) :
    Function.Injective (massPairSubframe0245 (B:=B) (k:=k) anchor) := by
  intro x y h
  have h' : massPairFrame0245 anchor (x,(0:B→k)) =
      massPairFrame0245 anchor (y,(0:B→k)) := h
  exact congrArg Prod.fst (mass_pair_frame_injective_0245 anchor h')

omit [Fintype A] [Fintype B] in
private theorem diagonal_map_injective_0245
    (d : PairLabels0134 A B C → k) (hd : ∀ l,d l ≠ 0) :
    Function.Injective (coordinateDiagonal d) := by
  intro x y h
  funext l
  exact mul_left_cancel₀ (hd l) (congrFun h l)

omit [Fintype A] in
private theorem mass_pair_preserves_transverse_0245
    (a : A ⊕ C) (d ds : PairLabels0134 A B C → k) (hd : ∀ l,d l ≠ 0)
    (hold : Disjoint
      ((LinearMap.range (pairedFrame0134 (fun _ => 1))).map (coordinateDiagonal d))
      ((LinearMap.range rawPairSubframe0134).map (coordinateDiagonal ds))) :
    Disjoint ((LinearMap.range (massPairFrame0245 a)).map (coordinateDiagonal d))
      ((LinearMap.range (massPairSubframe0245 a)).map (coordinateDiagonal ds)) := by
  apply Submodule.disjoint_def.mpr
  intro z hz hw
  obtain ⟨x,⟨u,rfl⟩,hu⟩ := hz
  obtain ⟨y,⟨w,rfl⟩,hw⟩ := hw
  have he : (coordinateDiagonal d) (massPairFrame0245 a u) =
      (coordinateDiagonal ds) (massPairFrame0245 a (w,(0:B→k))) := hu.trans hw.symm
  have hb (i : B) : u.2 i = 0 := by
    have h := congrFun he (.inr (.inl i))
    change d _ * massPairFrame0245 a u (.inr (.inl i)) =
      ds _ * massPairFrame0245 a (w,(0:B→k)) (.inr (.inl i)) at h
    rw [mass_pair_single_0245,mass_pair_single_0245] at h
    change d (.inr (.inl i)) * u.2 i = ds (.inr (.inl i)) * 0 at h
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hd _)
  have hu' : u = (u.1,0) := Prod.ext rfl (funext hb)
  have hOld : (coordinateDiagonal d) (pairedFrame0134 (fun _ => (1:k)) u) =
      (coordinateDiagonal ds) (rawPairSubframe0134 w) := by
    funext l
    have h := congrFun he l
    change d l * massPairFrame0245 a u l =
      ds l * massPairFrame0245 a (w,(0:B→k)) l at h
    rw [hu',mass_pair_forget_singles_0245,mass_pair_forget_singles_0245] at h
    change d l * pairedFrame0134 (fun _ => (1:k)) u l =
      ds l * pairedFrame0134 (fun _ => (1:k)) (w,(0:B→k)) l
    rw [hu']
    apply mul_left_cancel₀ (mass_sign_nz_0245 l)
    simpa only [mul_left_comm (massSign0245 l)] using h
  have hz0 : (coordinateDiagonal ds) (rawPairSubframe0134 w) = 0 :=
    Submodule.disjoint_def.mp hold (coordinateDiagonal ds (rawPairSubframe0134 w))
      ⟨pairedFrame0134 (fun _ => (1:k)) u,⟨u,rfl⟩,hOld⟩
      ⟨rawPairSubframe0134 w,⟨w,rfl⟩,rfl⟩
  rw [← hw]
  funext l
  have hz := congrFun hz0 l
  change ds l * pairedFrame0134 (fun _ => (1:k)) (w,(0:B→k)) l = 0 at hz
  change ds l * massPairFrame0245 a (w,(0:B→k)) l = 0
  rw [mass_pair_forget_singles_0245, ← mul_left_comm (massSign0245 l),hz,mul_zero]

/-- Same slopes and original labels, but W is now compatible with
the zero-sum short witness. W′, D₀W and D*W retain their proven ranks. -/
theorem mass_pair_banks_transverse_0245 (a : A ⊕ C)
    (s : PairLabels0134 A B C → k) (s₀ star : k)
    (hs : Function.Injective s) (h₀ : ∀ l, s l ≠ s₀)
    (hstar : ∀ l,s l ≠ star) (ha : s₀ ≠ star) :
    let W := LinearMap.range (massPairFrame0245 a)
    let W' := LinearMap.range (massPairSubframe0245 a)
    let D₀ := coordinateDiagonal (slopeDiagonal0113 s s₀)
    let Dstar := coordinateDiagonal (slopeDiagonal0113 s star)
    W' ≤ W ∧ finrank k W = Fintype.card A + Fintype.card B ∧
      finrank k (W.map D₀) = Fintype.card A + Fintype.card B ∧
      finrank k (W.map Dstar) = Fintype.card A + Fintype.card B ∧
      finrank k (W'.map Dstar) = Fintype.card A ∧
      Disjoint W (W'.map Dstar) ∧ Disjoint (W.map D₀) (W'.map Dstar) := by
  dsimp only
  have hSub : range (massPairSubframe0245 (B:=B) (k:=k) a) ≤
      range (massPairFrame0245 a) := by
    rintro x ⟨u,rfl⟩
    exact ⟨(u,0),rfl⟩
  have hdim (d : PairLabels0134 A B C → k) (hd : ∀ l,d l ≠ 0) :
      finrank k ((range (massPairFrame0245 a)).map (coordinateDiagonal d)) =
        Fintype.card A + Fintype.card B := by
    have hi : Function.Injective ((coordinateDiagonal d).comp (massPairFrame0245 a)) :=
      fun x y e => mass_pair_frame_injective_0245 a (diagonal_map_injective_0245 d hd e)
    rw [←range_comp, LinearMap.finrank_range_of_inj hi,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card]
  have hstarNZ (l : PairLabels0134 A B C) : slopeDiagonal0113 s star l ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (hstar l))
  have h₀NZ (l : PairLabels0134 A B C) : slopeDiagonal0113 s s₀ l ≠ 0 :=
    inv_ne_zero (sub_ne_zero.mpr (h₀ l))
  have hSubDim : finrank k ((range (massPairSubframe0245 a)).map
      (coordinateDiagonal (slopeDiagonal0113 s star))) = Fintype.card A := by
    have hi : Function.Injective ((coordinateDiagonal (slopeDiagonal0113 s star)).comp
        (massPairSubframe0245 a)) :=
      fun x y e => mass_pair_subframe_injective_0245 a (diagonal_map_injective_0245 _ hstarNZ e)
    rw [←range_comp,LinearMap.finrank_range_of_inj hi,
      Module.finrank_fintype_fun_eq_card]
  have hId : coordinateDiagonal (fun _ : PairLabels0134 A B C => (1:k)) = LinearMap.id := by
    ext x l
    exact one_mul _
  obtain ⟨_,_,_,_,_,hOldW,hOldD⟩ := actual_pair_banks_0134 s s₀ star hs h₀ hstar ha
  have hw := mass_pair_preserves_transverse_0245 a
    (fun _ : PairLabels0134 A B C => (1:k)) (slopeDiagonal0113 s star)
    (fun _ => one_ne_zero) (by rwa [hId,Submodule.map_id])
  have hd := hdim (fun _ => (1:k)) (fun _ => one_ne_zero)
  rw [hId,Submodule.map_id] at hd
  exact ⟨hSub,hd,
    hdim _ h₀NZ,hdim _ hstarNZ,hSubDim,by simpa [hId] using hw,
    mass_pair_preserves_transverse_0245 a _ _ h₀NZ hOldD⟩

end RectangularH3.X2
#print axioms RectangularH3.X2.mass_pair_banks_transverse_0245
