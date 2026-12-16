import ShearColumn34

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

theorem col_head (hs : 3≤s) (h0 : s%3=0) :
    ∃ (a : Fin s) (P : Profile s d f ((2*d)%3)) (k : ℕ),
      3*k+2*((2*d)%3)=(s-1)*(s+2*d) ∧ Pack k (P.Prepared a) := by
  let j := (s-3)/3
  let E : Option ((Fin j × Fin 3) ⊕ Bool) ≃ Fin s := Fintype.equivOfCardEq (by
    simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool];unfold j;omega)
  let a := E none
  let z (k : Fin j) : Fin 3 ↪ Fin s :=
    ⟨fun i => E (some (.inl (k,i))),fun _ _ e =>
      congrArg Prod.snd (Sum.inl.inj (Option.some.inj (E.injective e)))⟩
  let w : Bool ↪ Fin s := ⟨fun b => E (some (.inr b)),fun _ _ e =>
    Sum.inr.inj (Option.some.inj (E.injective e))⟩
  let T := Fin (2*d/3)
  let U := Fin ((2*d)%3)
  let F : (T × Fin 3 ⊕ U) ≃ (Fin d × Bool) := Fintype.equivOfCardEq (by
    simp only [T,U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)
  let p (k : T) : Fin 3 ↪ Fin d × Bool := ⟨fun i => F (.inl (k,i)),fun _ _ e =>
    congrArg Prod.snd (Sum.inl.inj (F.injective e))⟩
  let v : U ↪ Fin d × Bool := ⟨fun k => F (.inr k),fun _ _ e => Sum.inr.inj (F.injective e)⟩
  obtain ⟨k,hk,K⟩ := ordinary (d:=d) (f:=f) a hs (by omega)
  have A := regular_rows (d:=d) (f:=f) a z
  have B := Pack.each (fun k : T => cols_three (f:=f) a w (p k))
  rw [show Fintype.card T=2*d/3 by simp [T]] at B
  refine ⟨a,colProfile w v,_,?_,((K.zip A).zip B).map ?_⟩
  · have he : s-1=3*j+2 := by unfold j;omega
    calc
      _ = 3*k+3*j*d*2+(3*(2*d/3)+(2*d)%3)*2 := by ring
      _ = _ := by rw [hk,he,show 3*(2*d/3)+(2*d)%3=2*d by omega];ring
  rintro S ⟨⟨old,l⟩,r⟩ H
  have known (i : Fin s) (ne : ∀ b, i≠w b) (p : Fin d) b : Cross S i p b := by
    obtain ⟨k,rfl⟩ := E.surjective i
    rcases k with (_|(⟨u,v⟩|c))
    · exact (H.own p b).1
    · exact l H u v p b
    · exact (ne c rfl).elim
  have endW (paid : ∀ k b, Cross S (w b) (v k).1 (v k).2) (t : Bool) (k : Fin d) b :
      Cross S (w t) k b := by
    obtain ⟨⟨u,i⟩|u,he⟩ := F.surjective (k,b)
    · have H' := r u H t i
      change Cross S (w t) (F (.inl (u,i))).1 (F (.inl (u,i))).2 at H'
      rw [he] at H'
      exact H'
    · have H' := paid u t
      change Cross S (w t) (F (.inr u)).1 (F (.inr u)).2 at H'
      rw [he] at H'
      exact H'
  refine col_prepared H known ?_ H
  intro paid _
  apply extend_head H
  rintro i (k|⟨p,b⟩)
  · exact old H i k
  by_cases ht : ∃ t,i=w t
  · obtain ⟨t,rfl⟩ := ht
    exact endW paid t p b
  exact known i (fun t e => ht ⟨t,e⟩) p b

#print axioms col_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
