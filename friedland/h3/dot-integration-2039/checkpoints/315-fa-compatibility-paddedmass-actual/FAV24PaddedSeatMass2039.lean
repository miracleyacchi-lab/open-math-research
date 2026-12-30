import FAV24SeatFill2039
import FAV24SeatCardinality2039

open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- The original actual row weights, extended by zero at unused seat
positions. No padding introduces an artificial physical point. -/
def paddedWeight2039 {m ell : ℕ} (e : Fin m↪Fin ell) (w : Fin m→ℕ) : Fin ell→ℕ :=
  Function.extend e w (fun _=>0)

theorem paddedWeightBound2039 {m ell d : ℕ} (e : Fin m↪Fin ell) (w : Fin m→ℕ)
    (cap : ∀u,w u≤d) (s : Fin ell) : paddedWeight2039 e w s≤d := by
  unfold paddedWeight2039
  by_cases h:s∈Set.range e
  · obtain ⟨u,rfl⟩ := h
    rw [e.injective.extend_apply]
    exact cap u
  · rw [Function.extend_apply' _ _ _ h]
    exact Nat.zero_le _

theorem paddedWeightTotal2039 {m ell : ℕ} (e : Fin m↪Fin ell) (w : Fin m→ℕ) :
    (∑s,paddedWeight2039 e w s)=∑u,w u := by
  classical
  let T : Finset (Fin ell) := Finset.univ.image e
  calc
    _ = ∑s∈T,paddedWeight2039 e w s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hn : s∉Set.range e := by
        rintro ⟨u,rfl⟩
        exact hs (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
      exact Function.extend_apply' _ _ _ hn
    _ = ∑u:Fin m,paddedWeight2039 e w (e u) := by
      unfold T
      rw [Finset.sum_image]
      exact fun x _ y _ h=>e.injective h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      exact e.injective.extend_apply _ _ _

/-- At each actual seat, a packet contributes exactly the weight of
its unique eval point if occupied, and zero if not occupied. -/
theorem paddedWeightAtSeat2039 {m ell : ℕ}
    (e : Fin m↪Fin ell) (w : Fin m→ℕ) (pi : Equiv.Perm (Fin ell)) (s : Fin ell) :
    (∑u:{u:Fin m//pi.symm (e u)=s},w u.val)=paddedWeight2039 e w (pi s) := by
  classical
  by_cases h:pi s∈Set.range e
  · obtain ⟨u,hu⟩ := h
    let x : {u:Fin m//pi.symm (e u)=s} := ⟨u,by rw [hu,pi.symm_apply_apply]⟩
    have eq : ∀y:{u:Fin m//pi.symm (e u)=s},y=x := by
      intro y
      apply Subtype.ext
      apply e.injective
      have h' := congrArg pi y.2
      rw [pi.apply_symm_apply,←hu] at h'
      exact h'
    calc
      _ = w x.val := by
        apply Finset.sum_eq_single x
        · intro y _ hy
          exact False.elim (hy (eq y))
        · simp
      _ = _ := by rw [←hu];exact (e.injective.extend_apply _ _ _).symm
  · have none : ∀u:{u:Fin m//pi.symm (e u)=s},False := by
      intro u
      apply h
      refine ⟨u.val,?_⟩
      exact (pi.apply_symm_apply _).symm.trans (congrArg pi u.2)
    rw [show paddedWeight2039 e w (pi s)=0 from Function.extend_apply' _ _ _ h]
    apply Finset.sum_eq_zero
    intro u _
    exact False.elim (none u)

/-- Actual reserved sites across variable-length packet groups. -/
def reservedSeatEquiv2039 {n ell : ℕ} (m : Fin n→ℕ)
    (e : ∀i,Fin (m i)↪Fin ell) (pi : Fin n→Equiv.Perm (Fin ell)) (s : Fin ell) :
    {x:Σi:Fin n,Fin (m i)//(pi x.1).symm (e x.1 x.2)=s}≃
      (Σi:Fin n,{u:Fin (m i)//(pi i).symm (e i u)=s}) where
  toFun x:=⟨x.val.1,⟨x.val.2,x.2⟩⟩
  invFun x:=⟨⟨x.1,x.2.val⟩,x.2.2⟩
  left_inv:=by rintro ⟨⟨i,u⟩,h⟩;rfl
  right_inv:=by rintro ⟨i,⟨u,h⟩⟩;rfl

theorem reservedSeatMass2039 {n ell : ℕ} (m : Fin n→ℕ)
    (e : ∀i,Fin (m i)↪Fin ell) (pi : Fin n→Equiv.Perm (Fin ell))
    (w : ∀i,Fin (m i)→ℕ) (s : Fin ell) :
    (∑x:{x:Σi:Fin n,Fin (m i)//(pi x.1).symm (e x.1 x.2)=s},w x.val.1 x.val.2)=
      ∑i,paddedWeight2039 (e i) (w i) (pi i s) := by
  classical
  let E := (reservedSeatEquiv2039 m e pi s).symm
  rw [←Equiv.sum_comp E (fun x:{x:Σi:Fin n,Fin (m i)//(pi x.1).symm (e x.1 x.2)=s}=>w x.val.1 x.val.2)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact paddedWeightAtSeat2039 (e i) (w i) (pi i) s

/-- The combined actual reserved and filler sites at one seat literally
have this disjoint union fiber. -/
def combinedSeatEquiv2039 {n ell : ℕ} (m : Fin n→ℕ)
    (e : ∀i,Fin (m i)↪Fin ell) (pi : Fin n→Equiv.Perm (Fin ell))
    (load : Fin ell→ℕ) (K : ℕ) (s : Fin ell) :
    {x:(Σi:Fin n,Fin (m i))⊕(Σj:Fin ell,Fin (K-load j))//
      Sum.elim (fun z=>(pi z.1).symm (e z.1 z.2)) Sigma.fst x=s}≃
      ({x:Σi:Fin n,Fin (m i)//(pi x.1).symm (e x.1 x.2)=s}⊕Fin (K-load s)) where
  toFun x:=match x with
    | ⟨.inl z,h⟩ => .inl ⟨z,h⟩
    | ⟨.inr ⟨j,z⟩,h⟩ => .inr (Fin.cast (congrArg (fun u=>K-load u) h) z)
  invFun x:=match x with
    | .inl z => ⟨.inl z.val,z.2⟩
    | .inr z => ⟨.inr ⟨s,z⟩,rfl⟩
  left_inv:=by
    rintro ⟨z,h⟩
    rcases z with z|⟨j,z⟩
    · rfl
    · change j=s at h
      subst j
      rfl
  right_inv:=by
    intro z
    rcases z with z|z <;> rfl

theorem combinedSeatMass2039 {n ell K : ℕ} (m : Fin n→ℕ)
    (e : ∀i,Fin (m i)↪Fin ell) (pi : Fin n→Equiv.Perm (Fin ell))
    (w : ∀i,Fin (m i)→ℕ)
    (load : Fin ell→ℕ)
    (read : ∀s,load s=∑i,paddedWeight2039 (e i) (w i) (pi i s))
    (cap : ∀s,load s≤K) (s : Fin ell) :
    (∑x:{x:(Σi:Fin n,Fin (m i))⊕(Σj:Fin ell,Fin (K-load j))//
      Sum.elim (fun z=>(pi z.1).symm (e z.1 z.2)) Sigma.fst x=s},
      Sum.elim (fun z=>w z.1 z.2) (fun _=>1) x.val)=K := by
  classical
  let E := (combinedSeatEquiv2039 m e pi load K s).symm
  rw [←Equiv.sum_comp E (fun x:{x:(Σi:Fin n,Fin (m i))⊕(Σj:Fin ell,Fin (K-load j))//
      Sum.elim (fun z=>(pi z.1).symm (e z.1 z.2)) Sigma.fst x=s}=>
      Sum.elim (fun z=>w z.1 z.2) (fun _=>1) x.val)]
  rw [Fintype.sum_sum_type]
  change (∑x:{x:Σi:Fin n,Fin (m i)//(pi x.1).symm (e x.1 x.2)=s},w x.val.1 x.val.2)+
    (∑_:Fin (K-load s),1)=K
  rw [reservedSeatMass2039,←read]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact Nat.add_sub_of_le (cap s)

#print axioms paddedWeightTotal2039
#print axioms paddedWeightAtSeat2039
#print axioms reservedSeatMass2039
#print axioms combinedSeatMass2039
end
end RectangularH3.FA2039S
