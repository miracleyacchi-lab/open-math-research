import MatchingJointDonor

namespace RectangularH3.MatchingCaseThree.Joint
open Matrix MvPolynomial
noncomputable section

/-! The joint donor chart remains onto when the donor has more than
the number of allocated active coordinates. This treats the unmatched
rows with no further dimension restrictions. -/
theorem joint_witness_at_least {b c r t q d : ℕ} (G : (Fin t ⊕ (Fin q×Fin t)) ↪ Fin r)
    (u : Fin t) (ht : q*d+1≤t) (hb : b=t+d+1) :
    ∃ p : Boundary.PairVar b c r → ℂ, Function.Surjective
      ((jointDMatrix (b:=b) (c:=c) G u).map (eval p)).mulVec := by
  classical
  let I := Fin q×Fin d
  obtain ⟨E₀⟩ : Nonempty (Option I ↪ Fin t) := Function.Embedding.nonempty_of_card_le (by
    simp only [I,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]; omega)
  let E := E₀.trans (Equiv.swap (E₀ none) u).toEmbedding
  have hE : E none=u := Equiv.swap_apply_left _ _
  let p₀ : Option I ↪ Fin b := E.trans (Fin.castLEEmb (by omega))
  let e : I ↪ Fin b := ⟨fun i => p₀ (some i),fun _ _ h => Option.some.inj (p₀.injective h)⟩
  let center := p₀ none
  have hcenter (j : Fin q) : center ∈ Cut e j := by
    intro H
    obtain ⟨i,hi⟩ := H
    have h := p₀.injective (show p₀ (some (j,i))=p₀ none from hi)
    cases h
  let hC (j : Fin q) : Fintype.card (Cut e j)=t+1 := by
    let shift : Fin d→Fin b := fun i => e (j,i)
    have hshift : Function.Injective shift := fun i i' h => (Prod.mk.inj (e.injective h)).2
    have hcard : Fintype.card (Set.range shift)=d :=
      (Fintype.card_congr (Equiv.ofInjective shift hshift).symm).trans (Fintype.card_fin d)
    have hcomp : Fintype.card ((Set.range shift)ᶜ : Set (Fin b))=t+1 := by
      rw [Fintype.card_compl_set,Fintype.card_fin,hcard]
      omega
    exact (Fintype.card_congr (Equiv.setCongr
      (show Cut e j=(Set.range shift)ᶜ from rfl))).trans hcomp
  let B₀ (j : Fin q) : Fin t⊕Unit ≃ Cut e j := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,hC])
  let B (j : Fin q) : Fin t⊕Unit ≃ Cut e j :=
    (B₀ j).trans (Equiv.swap (B₀ j (.inr ())) ⟨center,hcenter j⟩)
  have hB (j : Fin q) : B j (.inr ())=⟨center,hcenter j⟩ := Equiv.swap_apply_left _ _
  let axis (i : Fin b) : Fin b → ℂ := fun j => if j=i then 1 else 0
  let donY (l : Fin t) : Fin b → ℂ := Function.extend E (fun j => axis (p₀ j)) (fun _ _ => 0) l
  have hdonY (j : Option I) (x : Fin b) : donY (E j) x = axis (p₀ j) x :=
    congrFun (E.injective.extend_apply _ _ j) x
  let vals : (Fin t ⊕ (Fin q×Fin t)) → Fin b → ℂ :=
    Sum.elim donY
      (fun ji => axis ((B ji.1 (.inl ji.2)).val))
  let f := Function.extend G vals (fun _ _ => 0)
  let raw : Boundary.PairVar b c r → ℂ :=
    fun p => Sum.elim (f p.1) (fun _ => 0) p.2
  have hraw (i : Fin t ⊕ (Fin q×Fin t)) (x : Fin b) :
      raw (G i,.inl x)=vals i x := by
    change f (G i) x=_
    exact congrFun (G.injective.extend_apply vals (fun _ _ => 0) i) x
  let col : TypedKey e ↪ (Fin t ⊕ (Fin q×(Fin t⊕Unit))) :=
    ⟨fun s => s.elim (fun i => .inl (E (some i))) (fun j => .inr (j.1,(B j.1).symm j.2)),by
      intro i j h
      cases i <;> cases j
      · exact congrArg Sum.inl (Option.some.inj (E.injective (Sum.inl.inj h)))
      · cases h
      · cases h
      · rename_i i j
        obtain ⟨iu,ix⟩ := i
        obtain ⟨ju,jx⟩ := j
        have H := Prod.mk.inj (Sum.inr.inj h)
        have he : iu=ju := H.1
        subst ju
        have hX : ix=jx := (B iu).symm.injective H.2
        subst jx
        rfl⟩
  have hT : (((jointDMatrix (b:=b) (c:=c) G u).map (eval raw)).submatrix id col) =
      (coordinateModel e).submatrix id (fun s : TypedKey e => s.elim Sum.inl
        (fun a => Sum.inr (a.1,a.2.val))) := by
    ext p s
    rcases p with ⟨j,x⟩
    rcases s with i|⟨l,w⟩
    · change eval raw (X (G (.inl (E (some i))),.inl x)) = if x=e i then 1 else 0
      rw [eval_X,hraw]
      change donY (E (some i)) x = _
      rw [hdonY]
      rfl
    · have hz : w.val∉Set.range (fun d' : Fin d => e (l,d')) := w.property
      have H := (B l).apply_symm_apply w
      change eval raw (jointDMatrix (b:=b) (c:=c) G u (j,x) (.inr (l,(B l).symm w))) =
        if j=l ∧ x=w.val ∧ w.val∉Set.range (fun d' : Fin d => e (l,d')) then 1 else 0
      cases hS : (B l).symm w with
      | inl v =>
        rw [hS] at H
        have hV : (B l (.inl v)).val=w.val := congrArg Subtype.val H
        change eval raw (if l=j then X (G (.inr (l,v)),.inl x) else 0)=_
        by_cases hj : l=j
        · rw [if_pos hj,eval_X,hraw]
          change (if x=(B l (.inl v)).val then 1 else 0)=_
          rw [hV]
          simp only [← hj, eq_self, true_and, hz, not_false_eq_true, and_true]
        · simp [hj,Ne.symm hj]
      | inr v =>
        cases v
        rw [hS,hB] at H
        have hV : center=w.val := congrArg Subtype.val H
        change eval raw (if l=j then X (G (.inl u),.inl x) else 0)=_
        by_cases hj : l=j
        · rw [if_pos hj,eval_X,hraw]
          change donY u x = _
          rw [← hE,hdonY]
          change (if x=p₀ none then 1 else 0)=_
          rw [show p₀ none=w.val from hV]
          simp only [← hj, eq_self, true_and, hz, not_false_eq_true, and_true]
        · simp [hj,Ne.symm hj]
  refine ⟨raw,onto_from_embed _ col ?_⟩
  rw [hT]
  exact typed_model_surj e

#print axioms joint_witness_at_least
end
end RectangularH3.MatchingCaseThree.Joint
