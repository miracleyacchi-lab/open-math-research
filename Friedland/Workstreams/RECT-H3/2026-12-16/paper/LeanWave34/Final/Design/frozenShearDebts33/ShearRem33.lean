import ShearCross32
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

/-- One product on a residual double-column against the two old rows.
The other row's moment yields the missing independent direction. -/
theorem cols_one (a : Fin s) (z : Bool ↪ Fin s) (p : Fin d × Bool) :
    Pack 1 (fun S : Lab s d f => Owned a S → ∀ b, Cross S (z b) p.1 p.2) := by
  let j : Col s d f := y (.inr p)
  refine Pack.one (two (.inl (z false)) (.inl (z true))) (e j) ?_
  intro S prod H
  have both (w) : cell (.inl (z false)) j w+cell (.inl (z true)) j w ∈ S := by
    convert prod w using 1
    funext k
    simp only [cell,ten,two,Pi.add_apply]
    ring
  have ne : (Sum.inl (z false) : Owner s d)≠.inl (z true) :=
    fun e => z.injective.ne Bool.false_ne_true (Sum.inl.inj e)
  have T := triple S ne (show (Sum.inl (z false) : Owner s d)≠.inr p by simp)
    (by simp) (H.oldRow _ _) ((S.add_mem_iff_left (H.oldRow (z true) j)).mp (both _)) (H.right _ _)
  rintro (_|_) w
  · exact T w
  · exact (S.add_mem_iff_right (T w)).mp (both w)

theorem rem_cols (a : Fin s) (z : Bool ↪ Fin s) :
    Pack (2*d/3*2+(2*d)%3) (fun S : Lab s d f => Owned a S → ∀ j p b, Cross S (z j) p b) := by
  let T := Fin (2*d/3)
  let U := Fin ((2*d)%3)
  let E : (T × Fin 3 ⊕ U) ≃ (Fin d × Bool) := Fintype.equivOfCardEq (by
    simp only [T,U,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)
  let p (j : T) : Fin 3 ↪ Fin d × Bool := ⟨fun i => E (.inl (j,i)),fun _ _ e =>
    congrArg Prod.snd (Sum.inl.inj (E.injective e))⟩
  let v (j : U) := E (.inr j)
  have m := Pack.each (n:=2) (R:=fun j : T => fun S : Lab s d f =>
    Owned a S → ∀ b i, Cross S (z b) (p j i).1 (p j i).2) (fun j => cols_three a z (p j))
  have n := Pack.each (n:=1) (R:=fun j : U => fun S : Lab s d f =>
    Owned a S → ∀ b, Cross S (z b) (v j).1 (v j).2) (fun j => cols_one a z (v j))
  apply Pack.with_count _ (show Fintype.card T*2+Fintype.card U*1=2*d/3*2+(2*d)%3 by simp [T,U])
  apply (m.zip n).map
  rintro S ⟨l,r⟩ H u k b
  obtain ⟨⟨j,i⟩|j,he⟩ := E.surjective (k,b)
  · have H' := l j H u i
    change Cross S (z u) (E (.inl (j,i))).1 (E (.inl (j,i))).2 at H'
    rw [he] at H'
    exact H'
  · have H' := r j H u
    unfold v at H'
    rw [he] at H'
    exact H'

theorem rem_cross (hs : 3≤s) (h0 : s%3=0) :
    ∃ (a : Fin s) (k : ℕ), 3*k=(s-1)*d*2+(2*d)%3 ∧ Pack k (Rest (d:=d) (f:=f) a) := by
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
  have A := regular_rows (d:=d) (f:=f) a z
  have B := rem_cols (d:=d) (f:=f) a w
  refine ⟨a,_,?_,(A.zip B).map ?_⟩
  · have he : s-1=3*j+2 := by unfold j;omega
    rw [he]
    calc
      _ = (3*j)*d*2+(3*(2*d/3)+(2*d)%3)*2+(2*d)%3 := by ring
      _ = _ := by rw [show 3*(2*d/3)+(2*d)%3=2*d by omega];ring
  · rintro S ⟨l,r⟩ H i p b
    obtain ⟨k,rfl⟩ := E.surjective i
    rcases k with (_|(⟨v,u⟩|c))
    · exact (H.own p b).1
    · exact l H v u p b
    · exact r H c p b

#print axioms cols_one
#print axioms rem_cross
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
