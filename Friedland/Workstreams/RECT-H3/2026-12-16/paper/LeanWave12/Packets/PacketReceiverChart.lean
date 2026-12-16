import PacketReceiverCells
import PacketOverflowSection

namespace RectangularH3.Packet.VariableReceiver
open Matrix MvPolynomial
noncomputable section
variable {P : Type*} {k e n s : ℕ}
abbrev Raw (M : P → ℕ) (n k e : ℕ) := (Labels M ⊕ Fin n) × (Fin k ⊕ Fin e)

def productMatrix (M : P → ℕ) (Cross : Fin s → Edges M) :
    Matrix (Fin k × Fin e) (Fin s ⊕ Fin n) (MvPolynomial (Raw M n k e) ℂ) :=
  fun (j,p) i => match i with
  | .inl i => X (.inl (left (Cross i)),.inl j) * X (.inl (right (Cross i)),.inr p)
  | .inr i => X (.inr i,.inl j) * X (.inr i,.inr p)

theorem chart (M : P → ℕ) (Cross : Fin s ↪ Edges M)
    (y : Labels M ↪ Fin k) (h : ∀ p, M p≤e) (hn : k*e≤s+n) :
    Chart (fun z : Raw M n k e → ℂ => Function.Surjective
      ((productMatrix M Cross).map (eval z)).mulVec) := by
  classical
  let D := Fin k × Fin e
  let E : Fin s ↪ D := Cross.trans (edgeCoord M y h)
  obtain ⟨J⟩ := complement_labels E hn
  let coords (i : Fin n) : Option D :=
    if h : ∃ j, J j=i then some h.choose.val else none
  have hit (j : {x : D // x ∉ Set.range E}) : coords (J j) = some j.val := by
    have he : ∃ i, J i=J j := ⟨j,rfl⟩
    simp only [coords,dif_pos he,J.injective he.choose_spec]
  let lab : D → Fin s ⊕ Fin n := fun v =>
    if h : ∃ i, E i=v then .inl h.choose
      else .inr (J ⟨v, h⟩)
  have hl : Function.Injective lab := by
    intro p q he
    by_cases hp : ∃ i, E i=p <;> by_cases hq : ∃ i, E i=q
    · simp only [lab,dif_pos hp,dif_pos hq,Sum.inl.injEq] at he
      exact hp.choose_spec.symm.trans ((congrArg E he).trans hq.choose_spec)
    · simp [lab,hp,hq] at he
    · simp [lab,hp,hq] at he
    · have hh : J ⟨p,hp⟩=J ⟨q,hq⟩ := by
        simpa only [lab,dif_neg hp,dif_neg hq,Sum.inr.injEq] using he
      exact congrArg Subtype.val (J.injective hh)
  let seed : Raw M n k e → ℂ := fun (i,ax) =>
    match i with
    | .inl i => if ax = .inl (y i) ∨ ax = .inr (Fin.castLE (h i.1) i.2) then 1 else 0
    | .inr i => (coords i).elim 0 (fun v => if ax = .inl v.1 ∨ ax = .inr v.2 then 1 else 0)
  let A : Matrix D (Fin s ⊕ Fin n) ℂ := (productMatrix M Cross).map (eval seed)
  have hrow (t : Fin s) (i : D) : eval seed (productMatrix M Cross i (.inl t)) =
      if i=E t then 1 else 0 := by
    rcases i with ⟨i,p⟩
    simp only [productMatrix,map_mul,eval_X,seed,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq,
      or_false,false_or]
    change (if i=(E t).1 then (1:ℂ) else 0) *
      (if p=(E t).2 then (1:ℂ) else 0) = if (i,p)=E t then 1 else 0
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  have hid : A.submatrix id lab = 1 := by
    ext i j
    by_cases hj : ∃ p, E p=j
    · have he := hj.choose_spec
      change (eval seed) (productMatrix M Cross i (lab j)) = _
      rw [show lab j = .inl hj.choose from dif_pos hj]
      rw [hrow,he,Matrix.one_apply]
    · change (eval seed) (productMatrix M Cross i (lab j)) = _
      rw [show lab j = .inr (J ⟨j,hj⟩) from dif_neg hj]
      rcases i with ⟨i,p⟩
      simp only [productMatrix,map_mul,eval_X,seed,hit,Option.elim_some,reduceCtorEq,
        Sum.inl.injEq,Sum.inr.injEq,or_false,false_or,Matrix.one_apply,Prod.ext_iff]
      split_ifs <;> simp_all
  apply chart_surjective (productMatrix M Cross) seed
  intro v
  refine ⟨Function.extend (⟨lab,hl⟩ : D ↪ _) v (fun _ => 0),?_⟩
  change A.mulVec _ = _
  rw [Overflow.matrix_extend]
  change A.submatrix id lab *ᵥ v = v
  rw [hid, Matrix.one_mulVec]

#print axioms chart
end
end RectangularH3.Packet.VariableReceiver
