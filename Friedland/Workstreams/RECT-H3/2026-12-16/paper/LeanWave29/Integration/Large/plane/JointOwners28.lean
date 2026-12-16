import OwnerAxisMarks28
import CombinedOwners28

/-! A rectangular array of d genuine contact lifts at p owners is
    simultaneously independent modulo all p selected radial vectors. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b c r p d N : ℕ}

def jointOwners28 (d : ℕ) (out : Fin N ↪ Fin r) (t : Fin p ↪ Fin r)
    (z : TripleMarks28 r a b c → ℂ) : Prop :=
  ∃ u : Fin p → Fin d → Vel28 r a b c → ℂ, (∀ i l, u i l ∈ jacKernel28 z) ∧
    LinearIndependent ℂ (fun l : Fin p × Fin d =>
      (selectedRadials28 out (z ∘ Sum.inl)).mkQ (component28 z (t l.1) (u l.1 l.2)))

theorem joint_at_point28 (t : Fin p ↪ Fin r) (out : Fin N ↪ Fin r)
    (ho : (Set.range out)ᶜ = Set.range t) (z : TripleMarks28 r a b c → ℂ)
    (hx : LinearIndependent ℂ (xMark28 z ∘ t)) (hy : LinearIndependent ℂ (yMark28 z ∘ t))
    (hc : ∀ i, OwnerChoice28 d (t i) (others28 t i) z) :
    jointOwners28 d out t z := by
  choose u hu hi hv using hc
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
  have he' := (Submodule.Quotient.mk_eq_zero (ownLine28 z (t i))).mpr he
  change (ownLine28 z (t i)).mkQ (component28 z (t i) (A i)) = 0 at he'
  simp only [A,map_sum,map_smul] at he'
  exact Fintype.linearIndependent_iff.mp (hi i) (fun k => f (i,k)) he' l

theorem joint_owners28 (hs : Strict a b c) (hp : p ≤ a) (hb : p+d ≤ b)
    (t : Fin p ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (ho : (Set.range out)ᶜ = Set.range t) (i : Fin (expected a b c))
    (hg : Contact.Generic (OwnerMotion28 (a := a) (b := b) (c := c) d i)) :
    Contact.Generic (jointOwners28 (a := a) (b := b) (c := c) d out t) := by
  have hr := (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  apply ((owner_marks28 t hp (by omega : p ≤ b)).and
    (simultaneous_owners28 hr hb hh t i hg)).mono
  rintro z ⟨⟨hx,hy⟩,hc⟩
  exact joint_at_point28 t out ho z hx hy hc

theorem joint_singles28 (hs : Strict a b c) (hfail : ¬ SpanAt a b c)
    (hp : p ≤ a) (hb : p < b)
    (t : Fin p ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (ho : (Set.range out)ᶜ = Set.range t) :
    Contact.Generic (jointOwners28 (a := a) (b := b) (c := c) 1 out t) := by
  let i : Fin (expected a b c) := ⟨0,(expected_pos_lt_product hs).1⟩
  exact joint_owners28 hs hp hb t out ho i (one_owner28 hs hfail i)

#print axioms joint_at_point28
#print axioms joint_owners28
#print axioms joint_singles28
end
end RectangularH3.FortyEight
