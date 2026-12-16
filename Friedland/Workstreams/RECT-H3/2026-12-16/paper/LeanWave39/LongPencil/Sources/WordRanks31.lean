import OrbitKernel31
import CrossProfile29

/-! The single-word span has constant, positive generic dimension modulo
    the radials. The local costs are uniform by equivariance of this very
    word, not because a kernel basis was presumed symmetric. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r H w : ℕ}

theorem word_rank31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) :
    finrank ℂ (wordSpace31 u z) = Gale.rankC ((wordMatrix31 u).map (eval z)) := by
  have hinj : Function.Injective (flat28 a b) := by
    intro v w he
    funext j k
    exact congrFun he (j,k)
  have h := (Submodule.equivMapOfInjective (flat28 a b) hinj (wordSpace31 u z)).finrank_eq
  rw [← word_range31 u z] at h
  exact h

theorem word_interval31 (hs : Strict a b c) (hf : ¬ SpanAt a b c) :
    ∃ (u : KernelWord31 (expected a b c) a b c) (H : ℕ), WordSym31 u ∧ WordKer31 u ∧
      0 < H ∧ H < deficit a b c ∧ Contact.Generic (fun z =>
        finrank ℂ (wordSpace31 u z) = expected a b c + H) := by
  let r := expected a b c
  have hr := expected_pos_lt_product hs
  obtain ⟨z,⟨hz,hR⟩,hm⟩ := (((full_active28 hs hf).and
    (lift_open28 (radial_independent28 hr.2.le))).and (max_rank28 (jac28 r a b c))).nonempty
  let i : Fin r := ⟨0,hr.1⟩
  obtain ⟨v,hv,hn⟩ := hz i
  obtain ⟨u,huz,hsym,hker⟩ := orbit_kernel31 z hR hm v hv
  have hlt : radialSpan28 z < wordSpace31 u z := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    apply hn
    rw [← huz]
    exact h (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i)))
  have hpos := Submodule.finrank_lt_finrank_of_lt hlt
  unfold radialSpan28 at hpos
  rw [finrank_span_eq_card hR,Fintype.card_fin,word_rank31] at hpos
  obtain ⟨x,hx,hx'⟩ := ((max_rank28 (wordMatrix31 u)).and (proper_actual28 hf)).nonempty
  have hsub : wordSpace31 u x ≤ trueSpace28 x := by
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact true_component28 x j _ (hker x)
  have he := (Submodule.finrank_mono hsub).trans_lt hx'
  rw [word_rank31] at he
  have hle := hx z
  unfold deficit
  refine ⟨u,Gale.rankC ((wordMatrix31 u).map (eval x)) - expected a b c,
    hsym,hker,by omega,by omega,(max_rank28 (wordMatrix31 u)).mono ?_⟩
  intro y hy
  rw [word_rank31,le_antisymm (hx y) (hy x)]
  omega

theorem word_equivariant31 (u : KernelWord31 r a b c) (hs : WordSym31 u)
    (z : TripleMarks28 r a b c → ℂ) (τ : Equiv.Perm (Fin r)) :
    wordSpace31 u (z ∘ moveTriples28 a b c τ) = wordSpace31 u z := by
  apply le_antisymm (word_stable31 u hs _ _)
  have he : (z ∘ moveTriples28 a b c τ) ∘ moveTriples28 a b c τ.symm = z := by
    funext p
    change z (moveTriples28 a b c τ ((moveTriples28 a b c τ).symm p)) = z p
    rw [Equiv.apply_symm_apply]
  have h := word_stable31 u hs (z ∘ moveTriples28 a b c τ) τ.symm
  rw [he] at h
  exact h

theorem tangent_cost31 (F : Eqns30 r a b c) (i : Fin r)
    (z : TripleMarks28 r a b c → ℂ) :
    Gale.rankC ((localEq30 F i).map (eval z)) =
      finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
        (LinearMap.ker (sectionMap28 z F)).mkQ) := by
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) i)
  let f := sectionMap28 z F
  have he : LinearMap.range ((localEq30 F i).map (eval z)).mulVecLin =
      LinearMap.range (f.domRestrict T) := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨⟨_,in_tangent30 _ _ _⟩,(local_equation30 F i z v).symm⟩
    · rintro _ ⟨⟨_,⟨⟨x,y⟩,rfl⟩⟩,rfl⟩
      exact ⟨Sum.elim x y,local_equation30 F i z _⟩
  have h := (f.domRestrict T).finrank_range_add_finrank_ker
  have h' := ((LinearMap.ker f).mkQ.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict] at h
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ] at h'
  unfold Gale.rankC
  rw [he]
  exact Nat.add_right_cancel (h.trans h'.symm)

theorem word_uniform_cost31 (u : KernelWord31 r a b c) (hu : WordSym31 u) (hr : 0 < r) :
    ∃ w, Contact.Generic (fun z => ∀ i, finrank ℂ
      ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (wordSpace31 u z).mkQ) = w) := by
  classical
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨z,hz⟩ := (max_rank28 (localEq30 F i)).nonempty
  let w := Gale.rankC ((localEq30 F i).map (eval z))
  have hi : Contact.Generic (fun x => finrank ℂ
      ((LinearMap.range (pairMap28 (x ∘ Sum.inl) i)).map (wordSpace31 u x).mkQ) = w) := by
    apply ((max_rank28 (localEq30 F i)).and hF).mono
    rintro x ⟨hx,he⟩
    rw [← he,← tangent_cost31]
    exact le_antisymm (hz x) (hx z)
  refine ⟨w,Contact.generic_forall ?_⟩
  intro j
  let τ := Equiv.swap i j
  have ht : τ i = j := Equiv.swap_apply_left _ _
  rw [← ht]
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hi).mono
  intro x hx
  rw [word_equivariant31 u hu x τ] at hx
  exact hx

#print axioms word_rank31
#print axioms word_interval31
#print axioms word_equivariant31
#print axioms tangent_cost31
#print axioms word_uniform_cost31
end
end RectangularH3.FortyEight
