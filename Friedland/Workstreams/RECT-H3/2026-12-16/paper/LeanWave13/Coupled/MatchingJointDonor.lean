import MatchingJointCoordinates
import SliceOpen

namespace RectangularH3.MatchingCaseThree.Joint
open Matrix MvPolynomial
set_option maxHeartbeats 500000

noncomputable section

/-- Adjoining owner columns and the distinguished radial line removes
the need to choose varying quotient bases. -/
def jointDMatrix {b c r t q : ℕ} (G : (Fin t ⊕ (Fin q×Fin t)) ↪ Fin r) (u : Fin t) :
    Matrix (Fin q×Fin b) (Fin t ⊕ (Fin q × (Fin t ⊕ Unit)))
      (MvPolynomial (Boundary.PairVar b c r) ℂ) :=
  of fun p k =>
    match k with
    | .inl l => X (G (.inl l),.inl p.2)
    | .inr (j,.inl l) => if j=p.1 then X (G (.inr (j,l)),.inl p.2) else 0
    | .inr (j,.inr _) => if j=p.1 then X (G (.inl u),.inl p.2) else 0

theorem onto_from_embed {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I J ℂ) (e : K ↪ J) (h : Function.Surjective (M.submatrix id e).mulVec) :
    Function.Surjective M.mulVec := by
  classical
  intro w
  obtain ⟨v,hv⟩ := h w
  let x : J→ℂ := Function.extend e v 0
  refine ⟨x,?_⟩
  funext i
  rw [← hv]
  simp only [Matrix.mulVec_apply_eq_sum,Matrix.submatrix_apply,id_eq]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro j hj
    rw [show x j=0 from Function.extend_apply' _ _ _ hj,mul_zero]
  · intro k
    rw [show x (e k)=v k from e.injective.extend_apply _ _ _]

/-- The independent receiver tests are verified using actual original
label coordinates, not arbitrary prescribed quotient matrices. -/
theorem joint_witness {b c r t q d : ℕ} (G : (Fin t ⊕ (Fin q×Fin t)) ↪ Fin r)
    (u : Fin t) (ht : t=q*d+1) (hb : b=t+d+1) :
    ∃ p : Boundary.PairVar b c r → ℂ, Function.Surjective
      ((jointDMatrix (b:=b) (c:=c) G u).map (eval p)).mulVec := by
  classical
  let I := Fin q×Fin d
  let E₀ : Option I ≃ Fin t := Fintype.equivOfCardEq (by
    simp only [I,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]; omega)
  let E := E₀.trans (Equiv.swap (E₀ none) u)
  have hE : E none=u := Equiv.swap_apply_left _ _
  let p₀ : Option I ↪ Fin b := E.toEmbedding.trans (Fin.castLEEmb (by omega))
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
  let vals : (Fin t ⊕ (Fin q×Fin t)) → Fin b → ℂ :=
    Sum.elim (fun l => axis (p₀ (E.symm l)))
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
      change (if x=p₀ (E.symm (E (some i))) then 1 else 0)=_
      rw [Equiv.symm_apply_apply]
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
        have he : E.symm u=none := by rw [← hE,Equiv.symm_apply_apply]
        change eval raw (if l=j then X (G (.inl u),.inl x) else 0)=_
        by_cases hj : l=j
        · rw [if_pos hj,eval_X,hraw]
          change (if x=p₀ (E.symm u) then 1 else 0)=_
          rw [he,show p₀ none=w.val from hV]
          simp only [← hj, eq_self, true_and, hz, not_false_eq_true, and_true]
        · simp [hj,Ne.symm hj]
  refine ⟨raw,onto_from_embed _ col ?_⟩
  rw [hT]
  exact typed_model_surj e

theorem joint_generic {b c r t q d : ℕ} (G : (Fin t ⊕ (Fin q×Fin t)) ↪ Fin r)
    (u : Fin t) (ht : t=q*d+1) (hb : b=t+d+1) :
    Contact.Generic (fun p : Boundary.PairVar b c r → ℂ =>
      Function.Surjective ((jointDMatrix (b:=b) (c:=c) G u).map (eval p)).mulVec) :=
  Contact.generic_surjective _ (joint_witness G u ht hb)

#print axioms joint_generic
end
end RectangularH3.MatchingCaseThree.Joint
