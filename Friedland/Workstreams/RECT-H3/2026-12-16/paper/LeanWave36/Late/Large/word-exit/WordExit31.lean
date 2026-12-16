import SymmetricPlanes31
import LocalExit30

/-! Pass the same single-word span, projected costs and simultaneous
    lifts through the equivariant specialization in the retained-label
    rank test. No sampling of a plane independently of its marks. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r N H ρ w M : ℕ}

def familyContacts31 (S : SymmetricPlanes31 r a b c) (H ρ : ℕ)
    (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  finrank ℂ (S.space z) = r + H ∧
    ∃ Y : Fin (H+ρ) → Fin b → Fin a → ℂ,
      (∀ l, Y l ∈ LinearMap.range (pairMap28 (z ∘ Sum.inl) (t l)) ⊓ S.space z) ∧
      LinearIndependent ℂ (fun l => (selectedRadials28 out (z ∘ Sum.inl)).mkQ (Y l))

theorem family_transfer31 (S : SymmetricPlanes31 r a b c) (hr : r ≤ a*b)
    (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (hg : Contact.Generic (familyContacts31 S H ρ out t))
    (hw : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      CostCap30 (z ∘ Sum.inl) (S.space z) w)) :
    ∃ F : Fin b × Fin a → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ,
      StableSpace28 out F ∧ Contact.Generic (fun x => PointContacts28 H ρ out t F x ∧
        CostCap30 x (LinearMap.ker (sectionMap28 x F)) w) := by
  classical
  obtain ⟨F,hF⟩ := S.equations
  have hf : Contact.Generic (fun x : Marks25 r a b → ℂ =>
      ∀ g : outsideGroup28 out, g ≠ 1 → x ∘ action28 out a b g ≠ x) := by
    apply (radial_independent28 hr).mono
    intro z hi g h he
    apply h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply hi.injective
    change Radial25 (z ∘ action28 out a b g) i = Radial25 z i
    rw [he]
  have hall := ((hg.and hw).and hF).and (Contact.generic_forall fun g : outsideGroup28 out =>
    OneSided.generic_reindex (moveTriples28 a b c g.val) _ hF)
  obtain ⟨A,hA,he⟩ := generic_graph28 (action28 out a b) (thirdAction28 out c) rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) hf hall
  let F' := fun i j k => bind₁ (Sum.elim X A) (F i j k)
  refine ⟨F',?_,?_⟩
  · intro g
    apply hA.mono
    intro x hx
    unfold F'
    rw [graph_section28,graph_section28,he]
    change LinearMap.ker (sectionMap28 (graphValue28 A x ∘ moveTriples28 a b c g.val) F) ≤ _
    rw [hx.1.2,hx.2 g]
    exact S.stable (graphValue28 A x) g.val
  · apply hA.mono
    intro x hx
    unfold PointContacts28 F'
    rw [graph_section28,hx.1.2]
    exact ⟨⟨hx.1.1.1.1,fun i => S.radial _ (Submodule.subset_span (Set.mem_range_self i)),hx.1.1.1.2⟩,hx.1.1.2⟩

theorem no_family_contacts31 (S : SymmetricPlanes31 (expected a b c) a b c) (hs : Strict a b c)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (hcost : Contact.Generic (fun z => CostCap30 (z ∘ Sum.inl) (S.space z) (L a b-M)))
    (hg : Contact.Generic (familyContacts31 S H ρ out t)) :
    ¬ ExitTest30 a b c H N ρ M := by
  rintro ⟨w,n,q₀,a₀,scale,Kmax,hρ,hw,hq,ha,hscale,hk,hB,hkq,htest⟩
  have hr := (expected_pos_lt_product hs).2.le
  obtain ⟨F,hstable,hpt⟩ := family_transfer31 S hr out t hg
    (hcost.mono fun _ h i => (h i).trans (by unfold L; omega : L a b-M ≤ w))
  obtain ⟨u,v,hst,ho⟩ := arbitrary_lifts28 hr out t ht F hstable (hpt.mono fun _ h => h.1)
  have hR (i) : sectionEq28 F (radialSection28 a b i) := by
    apply section_generic28 _ _
    apply ho.mono
    intro z hz
    rw [radial_value28]
    exact hz.2.1 i
  have hX (i) : sectionEq28 F (liftSection28 (t i) (u i) (v i)) :=
    section_generic28 _ _ (ho.mono (fun _ h => h.2.2.1 i))
  apply no_sections28 hs hρ out t ht u v F hR hX hq ha hscale hk hB hkq htest
  apply ((ho.and hpt).and (lift_symmetry28 (ρ := ρ) out _ hst)).mono
  rintro z ⟨⟨⟨hd,_,_,hi⟩,⟨_,hc⟩⟩,hu⟩
  exact ⟨hd,hi,fun l => hc (t l),hu⟩

theorem no_family_planes31 (S : SymmetricPlanes31 (expected a b c) a b c) (hs : Strict a b c)
    (hd : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (S.space z) = expected a b c + H))
    (hM : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, M ≤ finrank ℂ (S.fiber z i)))
    (hcost : Contact.Generic (fun z => CostCap30 (z ∘ Sum.inl) (S.space z) (L a b-M))) :
    ¬ PlaneTest30 a b c H M := by
  rintro ⟨p,d,ρ,hp,hb,hM',hsize,htest⟩
  have hr := hp.trans (hs.ordered₁.trans (hs.ordered₂.trans (strict_labels28 hs)).le)
  obtain ⟨t,out,ho⟩ := owner_partition28 hr
  obtain ⟨e⟩ : Nonempty (Fin (H+ρ) ↪ Fin p × Fin d) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_prod] using hsize)
  have ht (l) : t (e l).1 ∉ Set.range out := by
    change t (e l).1 ∈ (Set.range out)ᶜ
    rw [ho]
    exact Set.mem_range_self _
  refine no_family_contacts31 S hs out (fun l => t (e l).1) ht hcost ?_ htest
  apply (hd.and (sym_joint31 S hs hp hb t out ho
    (hM.mono fun _ h i => hM'.trans (h i)))).mono
  rintro z ⟨hz,u,hu,hi⟩
  refine ⟨hz,fun l => component28 z (t (e l).1) (u (e l).1 (e l).2),?_,hi.comp e e.injective⟩
  exact fun l => ⟨in_tangent30 _ _ _,hu _ _⟩

#print axioms family_transfer31
#print axioms no_family_contacts31
#print axioms no_family_planes31
end
end RectangularH3.FortyEight
