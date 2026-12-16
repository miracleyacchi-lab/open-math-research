import ContactOpen

/-! Local simultaneous donor test: the receiver-specific auxiliary
columns remove their own marked Y span and the central donor line. -/
namespace RectangularH3.MatchingCaseThree.Joint
open MvPolynomial Matrix

noncomputable section

variable {J D Y H : Type*} [Fintype J] [Fintype D] [Fintype Y] [Fintype H]
    [DecidableEq J] [DecidableEq Y]

abbrev Key (J D Y : Type*) :=
  (J × D) ⊕ (J × Y)

/-- A coordinate model before discarding unnecessary auxiliary columns.
At output block j the donor coordinates of only chunk j are not
covered by its private coordinate columns. -/
def coordinateModel (embed : (J×D) ↪ Y) : Matrix (J×Y) (Key J D Y) ℂ :=
  of fun p s =>
    match s with
    | .inl u => if p.2=embed u then 1 else 0
    | .inr (j,y) => if p.1=j ∧ p.2=y ∧ y ∉ Set.range (fun d : D => embed (j,d)) then 1 else 0

theorem coordinateModel_surj (embed : (J×D) ↪ Y) :
    Function.Surjective (coordinateModel embed).mulVec := by
  classical
  intro T
  let shared (u : J×D) := T (u.1,embed u)
  let x (y : Y) : ℂ := ∑ u : J×D, (if y=embed u then 1 else 0)*shared u
  let aux (p : J×Y) := T p-x p.2
  refine ⟨Sum.elim shared aux,?_⟩
  funext p
  obtain ⟨j,y⟩ := p
  have hh : (coordinateModel embed).mulVec (Sum.elim shared aux) (j,y) =
      x y + (if y ∉ Set.range (fun d : D => embed (j,d)) then aux (j,y) else 0) := by
    rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
    simp only [coordinateModel,of_apply,Sum.elim_inl,Sum.elim_inr,x]
    congr 1
    rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single y]
      · by_cases h : y ∈ Set.range (fun d : D => embed (j,d)) <;> simp [h]
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    · intro j' _ hj'
      simp [Ne.symm hj']
    · simp
  rw [hh]
  by_cases h : y ∈ Set.range (fun d : D => embed (j,d))
  · rw [if_neg (not_not_intro h),add_zero]
    obtain ⟨d,rfl⟩ := h
    unfold x
    rw [Finset.sum_eq_single (j,d)]
    · simp [shared]
    · intro u _ hu
      have H : embed (j,d)≠embed u := fun e => hu (embed.injective e.symm)
      simp [H]
    · simp
  · rw [if_pos h]
    simp [aux,add_sub_cancel]

/-- Removed raw columns correspond to zeros, while every uncovered
private coordinate is available as one explicitly named owner slot. -/
def Cut (embed : (J×D) ↪ Y) (j : J) : Set Y :=
  (Set.range (fun d : D => embed (j,d)))ᶜ

instance cutFintype (embed : (J×D) ↪ Y) (j : J) : Fintype (Cut embed j) :=
  Fintype.ofFinite _

abbrev TypedKey (embed : (J×D) ↪ Y) :=
  (J×D) ⊕ (Σ j : J, Cut embed j)

/-- Surjectivity persists after deleting all forbidden private columns.
This version uses precisely the target-dependent owner-slot spaces. -/
theorem typed_model_surj (embed : (J×D) ↪ Y) :
    Function.Surjective
      ((coordinateModel embed).submatrix id
        (fun s : TypedKey embed => s.elim Sum.inl
          (fun a => Sum.inr (a.1,a.2.val)))).mulVec := by
  classical
  let e : TypedKey embed ↪ Key J D Y :=
    ⟨fun s => s.elim Sum.inl (fun a => Sum.inr (a.1,a.2.val)),by
      intro i j h
      cases i <;> cases j
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · rename_i u v
        obtain ⟨ju,yu⟩ := u
        obtain ⟨jv,yv⟩ := v
        have H := Sum.inr.inj h
        have H0 : ju=jv := (Prod.mk.inj H).1
        subst jv
        have hY : yu=yv := Subtype.ext (Prod.mk.inj H).2
        subst yv
        rfl⟩
  intro u
  obtain ⟨x,hx⟩ := coordinateModel_surj embed u
  refine ⟨x ∘ e,?_⟩
  rw [← hx]
  funext p
  simp only [Matrix.mulVec_apply_eq_sum,Matrix.submatrix_apply,Function.comp_apply]
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    cases j with
    | inl j => exact (hj ⟨.inl j,rfl⟩).elim
    | inr w =>
      obtain ⟨jj,yy⟩ := w
      have H : yy ∈ Set.range (fun d : D => embed (jj,d)) := by
        by_contra! hh
        exact hj ⟨.inr ⟨jj,⟨yy,hh⟩⟩,rfl⟩
      change (if p.1=jj ∧ p.2=yy ∧ yy∉Set.range (fun d : D => embed (jj,d))
        then (1:ℂ) else 0) * x (.inr (jj,yy)) = 0
      rw [if_neg (fun hh => hh.2.2 H),zero_mul]
  · intro j
    rfl

#print axioms coordinateModel_surj
#print axioms typed_model_surj
end
end RectangularH3.MatchingCaseThree.Joint
