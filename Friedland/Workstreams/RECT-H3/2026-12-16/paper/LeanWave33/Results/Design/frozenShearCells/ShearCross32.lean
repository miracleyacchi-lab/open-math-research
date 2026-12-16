import ShearBlock32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Cross (S : Lab s d f) (i : Fin s) (p : Fin d) (b : Bool) :=
  ∀ w, cell (.inl i) (y (.inr (p,b))) w ∈ S

theorem rows_three (a : Fin s) (z : Fin 3 ↪ Fin s) (p : Fin d) :
    Pack 2 (fun S : Lab s d f => Owned a S → ∀ i b, Cross S (z i) p b) := by
  let u : Fin 3 ↪ Fin (s+2*d) := ⟨fun i => code (.inl (z i)),fun _ _ e =>
    z.injective (Sum.inl.inj (code_inj e))⟩
  let v : Bool ↪ Fin (s+2*d) := ⟨fun b => code (.inr (p,b)),fun _ _ e =>
    congrArg Prod.snd (Sum.inr.inj (code_inj e))⟩
  have ne (i b) : u i≠v b := fun e => by have h := code_inj e;cases h
  apply (rectPack (fun i => (.inl (z i) : Row s d)) (fun b => (y (.inr (p,b)) : Col s d f))
    u v ne).map
  exact fun _ h H => h (fun i _ => H.oldRow (z i) _) (fun _ b => H.right _ (.inr (p,b)))

theorem cols_three (a : Fin s) (z : Bool ↪ Fin s) (p : Fin 3 ↪ Fin d × Bool) :
    Pack 2 (fun S : Lab s d f => Owned a S → ∀ b i, Cross S (z b) (p i).1 (p i).2) := by
  let u : Bool ↪ Fin (s+2*d) := ⟨fun b => code (.inl (z b)),fun _ _ e =>
    z.injective (Sum.inl.inj (code_inj e))⟩
  let v : Fin 3 ↪ Fin (s+2*d) := ⟨fun i => code (.inr (p i)),fun _ _ e =>
    p.injective (Sum.inr.inj (code_inj e))⟩
  have ne (b i) : u b≠v i := fun e => by have h := code_inj e;cases h
  apply (revPack (fun b => (.inl (z b) : Row s d)) (fun i => (y (.inr (p i)) : Col s d f))
    u v ne).map
  exact fun _ h H => h (fun b _ => H.oldRow (z b) _) (fun _ i => H.right _ (.inr (p i)))

theorem regular_rows {k : ℕ} (a : Fin s) (z : Fin k → Fin 3 ↪ Fin s) :
    Pack (k*d*2) (fun S : Lab s d f => Owned a S → ∀ j i p b, Cross S (z j i) p b) := by
  have m := Pack.each (R:=fun u : Fin k × Fin d => fun S : Lab s d f =>
    Owned a S → ∀ i b, Cross S (z u.1 i) u.2 b) (fun u => rows_three a (z u.1) u.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at m
  exact m.map (fun _ h H j i p b => h (j,p) H i b)

theorem regular_cols (a : Fin s) (z : Bool ↪ Fin s) (hd : d%3=0) :
    Pack (2*d/3*2) (fun S : Lab s d f => Owned a S → ∀ j p b, Cross S (z j) p b) := by
  let T := Fin (2*d/3)
  let E : (T × Fin 3) ≃ (Fin d × Bool) := Fintype.equivOfCardEq (by
    simp only [T,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega)
  let p (j : T) : Fin 3 ↪ Fin d × Bool := ⟨fun i => E (j,i),fun _ _ e =>
    congrArg Prod.snd (E.injective e)⟩
  have m := Pack.each (R:=fun j : T => fun S : Lab s d f =>
    Owned a S → ∀ b i, Cross S (z b) (p j i).1 (p j i).2) (fun j => cols_three a z (p j))
  apply Pack.with_count _ (show Fintype.card T*2=2*d/3*2 by simp [T])
  apply m.map
  intro S h H u k b
  obtain ⟨⟨j,i⟩,he⟩ := E.surjective (k,b)
  have H' := h j H u i
  change Cross S (z u) (E (j,i)).1 (E (j,i)).2 at H'
  rw [he] at H'
  exact H'

def Rest (a : Fin s) (S : Lab s d f) := Owned a S → ∀ i p b, Cross S i p b

theorem full_cross (hs : 3≤s) (h : s%3≠2) (hmod : s%3=0 → d%3=0) :
    ∃ (a : Fin s) (k : ℕ), 3*k=(s-1)*d*2 ∧ Pack k (Rest (d:=d) (f:=f) a) := by
  by_cases h0 : s%3=0
  · let j := (s-3)/3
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
    have B := regular_cols (f:=f) a w (hmod h0)
    refine ⟨a,j*d*2+2*d/3*2,?_,(A.zip B).map ?_⟩
    · have he : s-1=3*j+2 := by unfold j;omega
      rw [he]
      have hd : 3*(2*d/3)=2*d := by have := hmod h0;omega
      calc
        _ = (3*j)*d*2+3*(2*d/3)*2 := by ring
        _ = _ := by rw [hd];ring
    · rintro S ⟨l,r⟩ H i p b
      obtain ⟨k,rfl⟩ := E.surjective i
      rcases k with (_|(⟨v,u⟩|c))
      · exact (H.own p b).1
      · exact l H v u p b
      · exact r H c p b
  · let j := (s-1)/3
    let E : Option (Fin j × Fin 3) ≃ Fin s := Fintype.equivOfCardEq (by
      simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin];unfold j;omega)
    let a := E none
    let z (k : Fin j) : Fin 3 ↪ Fin s :=
      ⟨fun i => E (some (k,i)),fun _ _ e => congrArg Prod.snd (Option.some.inj (E.injective e))⟩
    have A := regular_rows (d:=d) (f:=f) a z
    refine ⟨a,j*d*2,?_,A.map ?_⟩
    · rw [show s-1=3*j by unfold j;omega];ring
    · intro S l H i p b
      obtain ⟨k,rfl⟩ := E.surjective i
      rcases k with (_|⟨v,u⟩)
      · exact (H.own p b).1
      · exact l H v u p b

#print axioms full_cross
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
