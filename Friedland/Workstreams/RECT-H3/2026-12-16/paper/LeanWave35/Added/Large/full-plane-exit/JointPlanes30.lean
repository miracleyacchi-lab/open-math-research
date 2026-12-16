import UniformLocal30

/-! Select directions from the entire intersection plane, not just
    directions occurring as projections of actual kernel vectors.
    The simultaneous independence is modulo the selected radials. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r N d s p : ℕ}

def LocalChoice30 (d : ℕ) (i : Fin r) (e : Fin s ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin d → Vel28 r a b c → ℂ, (∀ l, component28 z i (u l) ∈ trueSpace28 z) ∧
    LinearIndependent ℂ (fun l => (radialSpan28 z).mkQ (component28 z i (u l))) ∧
    LinearIndependent ℂ ((secondSpace28 (yMark28 z i) (fun l j => u l (i,.inr (.inl j)))).mkQ ∘
      yMark28 z ∘ e)

theorem local_reindex30 (i : Fin r) (e f : Fin s ↪ Fin r)
    (he : i ∉ Set.range e) (hf : i ∉ Set.range f)
    (hg : Contact.Generic (LocalChoice30 (a := a) (b := b) (c := c) d i e)) :
    Contact.Generic (LocalChoice30 (a := a) (b := b) (c := c) d i f) := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair _ _ (append_injective28 i e he)
    (append_injective28 i f hf)
  have hfix : τ i = i := hτ (.inl ())
  have ht (l) : τ (e l) = f l := hτ (.inr l)
  apply (OneSided.generic_reindex (moveTriples28 a b c τ) _ hg).mono
  rintro z ⟨u,hu,hi,hv⟩
  have ee (l) : component28 (z ∘ moveTriples28 a b c τ) i (u l) =
      component28 z i (u l) := by
    funext j k
    simp [component28,pairMap28,moveTriples28,hfix]
  have ey : yMark28 (z ∘ moveTriples28 a b c τ) ∘ e = yMark28 z ∘ f := by
    funext l j
    simp [yMark28,moveTriples28,ht]
  have ey' : yMark28 (z ∘ moveTriples28 a b c τ) i = yMark28 z i := by
    funext j
    simp [yMark28,moveTriples28,hfix]
  refine ⟨u,?_,?_,?_⟩
  · intro l
    rw [← ee]
    exact true_stable28 z τ (hu l)
  · simp_rw [ee] at hi
    rw [move_radials29] at hi
    exact hi
  · rw [ey,ey'] at hv
    exact hv

theorem local_choice30 (hr : b ≤ r) (hh : r ≤ a*b) (hb : s+d+1 ≤ b)
    (i : Fin r) (f : Fin s ↪ Fin r) (hf : i ∉ Set.range f)
    (hd : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      d ≤ finrank ℂ (localPlane30 z i))) :
    Contact.Generic (LocalChoice30 (a := a) (b := b) (c := c) d i f) := by
  obtain ⟨w,hw⟩ := local_witness30 hh i hd
  obtain ⟨e,he,hg⟩ := expose_second28 hr hb i (fun l j => w l (.inr j))
  apply local_reindex30 i e f he hf
  exact (hw.and hg).mono fun x h => ⟨localValue30 w x,h.1.1,h.1.2,h.2⟩

def jointLocal30 (d : ℕ) (out : Fin N ↪ Fin r) (t : Fin p ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin p → Fin d → Vel28 r a b c → ℂ,
    (∀ i l, component28 z (t i) (u i l) ∈ trueSpace28 z) ∧
    LinearIndependent ℂ (fun l : Fin p × Fin d =>
      (selectedRadials28 out (z ∘ Sum.inl)).mkQ (component28 z (t l.1) (u l.1 l.2)))

theorem joint_local30 (hs : Strict a b c) (hp : p ≤ a) (hb : p+d ≤ b)
    (t : Fin p ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (ho : (Set.range out)ᶜ = Set.range t)
    (hg : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      ∀ i, d ≤ finrank ℂ (localPlane30 z i))) :
    Contact.Generic (jointLocal30 (a := a) (b := b) (c := c) d out t) := by
  have hr := (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  have hc := Contact.generic_forall (fun j : Fin p => local_choice30 hr hh
    (by have := j.isLt;omega : p-1+d+1 ≤ b) (t j) (others28 t j)
    (others_ne28 t j) (hg.mono fun _ h => h (t j)))
  apply ((owner_marks28 t hp (by omega : p ≤ b)).and hc).mono
  rintro z ⟨⟨hx,hy⟩,h⟩
  choose u hu hi hv using h
  refine ⟨u,hu,?_⟩
  rw [Fintype.linearIndependent_iff]
  rintro f hf ⟨i,l⟩
  let A := fun j => ∑ k, f (j,k) • u j k
  have hl := fun j => owner_line28 t z j (u j) (fun k => f (j,k)) (hv j)
  have hm : (∑ j, component28 z (t j) (A j)) ∈
      Submodule.span ℂ (Set.range (Radial25 (z ∘ Sum.inl) ∘ t)) := by
    rw [Set.range_comp,← ho]
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (selectedRadials28 out (z ∘ Sum.inl)).mkQ (∑ j, component28 z (t j) (A j)) = 0
    rw [Fintype.sum_prod_type] at hf
    simp only [A,map_sum,map_smul]
    exact hf
  have he := combined_radial28 t z hx hy A hl hm i
  have hle : ownLine28 z (t i) ≤ radialSpan28 z :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  have he' := (Submodule.Quotient.mk_eq_zero (radialSpan28 z)).mpr (hle he)
  change (radialSpan28 z).mkQ (component28 z (t i) (A i)) = 0 at he'
  simp only [A,map_sum,map_smul] at he'
  exact Fintype.linearIndependent_iff.mp (hi i) (fun k => f (i,k)) he' l

#print axioms local_reindex30
#print axioms local_choice30
#print axioms joint_local30
end
end RectangularH3.FortyEight
