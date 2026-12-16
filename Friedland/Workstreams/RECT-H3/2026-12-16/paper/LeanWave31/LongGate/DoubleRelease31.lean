import DoubleRows31

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section
variable {n g h d f : ℕ} {S : Lab n g h d f}

abbrev load (n g h : ℕ) := 2*(n+pairs g h)+2

def Rest (S : Lab n g h d f) (p : Block g h) (l : Owner n g h) :=
  ∀ i, i≠l → ∀ b w, cell (row p b) (y i) w ∈ S

def excluded (p : Block g h) (l : Owner n g h) (hl : Foreign p l) :
    Option (Fin 4) ↪ Owner n g h where
  toFun 
    | none => l
    | some i => .inr (p,i)
  inj' := by
    rintro (_|i) (_|j)
    · exact fun _ => rfl
    · exact fun e => False.elim (hl j e.symm)
    · exact fun e => False.elim (hl i e)
    · intro e; exact congrArg some (congrArg Prod.snd (Sum.inr.inj e))

theorem release_except (p : Block g h) (l : Owner n g h) (hl : Foreign p l) :
    Pack (load n g h) (fun S : Lab n g h d f => Owned S → Rest S p l) := by
  classical
  let e := excluded p l hl
  let T := ((Set.range e)ᶜ : Set (Owner n g h))
  let : Fintype T := Fintype.ofFinite _
  let N := 2*(n+pairs g h)+1
  have hc : Fintype.card (Fin N × Bool)=Fintype.card T := by
    unfold T
    rw [Fintype.card_compl_set,Fintype.card_range,card_owner]
    simp only [Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,Fintype.card_option]
    unfold N count size
    omega
  let E := Fintype.equivOfCardEq hc
  let z (i : Fin N) (b : Bool) := (E (i,b)).val
  have hf (i b) : Foreign p (z i b) := by
    intro j hj
    exact (E (i,b)).property ⟨some j,hj⟩
  have points (i : Fin N) := foreign_pair (d:=d) (f:=f) p (z i false) (z i true)
    (hf i false) (hf i true) (by
      intro eq
      exact Bool.false_ne_true (congrArg Prod.snd (E.injective (Subtype.ext eq))))
  have h₁ := Pack.each (R:=fun i (S : Lab n g h d f) => Owned S → ∀ b,
      (∀ w, cell (row p b) (y (z i false)) w ∈ S) ∧
      (∀ w, cell (row p b) (y (z i true)) w ∈ S)) points
  have h₂ := Pack.zip h₁ (own_pair (n:=n) (d:=d) (f:=f) p)
  apply Pack.with_count (n:=Fintype.card (Fin N)*1+1) _ (by simp [N,load,Nat.add_assoc])
  apply h₂.map
  intro S h H i hi b w
  by_cases hcut : i∈Set.range e
  · obtain ⟨k,rfl⟩ := hcut
    cases k with
    | none => exact False.elim (hi rfl)
    | some k => exact h.2 H b k w
  · obtain ⟨⟨k,o⟩,hk⟩ := E.surjective ⟨i,hcut⟩
    have hv : i=z k o := congrArg Subtype.val hk.symm
    rw [hv]
    cases o with
    | false => exact (h.1 k H b).1 w
    | true => exact (h.1 k H b).2 w

#print axioms release_except
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
