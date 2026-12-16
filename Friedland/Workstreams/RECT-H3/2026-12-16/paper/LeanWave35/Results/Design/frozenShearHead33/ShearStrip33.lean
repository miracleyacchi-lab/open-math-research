import ShearClusters33
import ShearSolo33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Strip (a : Fin s) (S : Lab s d f) := Owned a S → ∀ j, Done S (.inr j)

/-- Free columns in triples and at most two final columns. -/
theorem blocks {m n : ℕ} (a : Fin s)
    (P : ∀ j : Fin 3 → Col s d f, Pack m (fun S => Owned a S → ∀ i, Done S (j i)))
    (Q : ∀ j : Fin (f%3) → Col s d f, Pack n (fun S => Owned a S → ∀ i, Done S (j i))) :
    Pack (f/3*m+n) (Strip (d:=d) (f:=f) a) := by
  let z : (Fin (f/3) × Fin 3 ⊕ Fin (f%3)) ≃ Fin f := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega)
  let u (i : Fin (f/3)) (k : Fin 3) : Col s d f := .inr (z (.inl (i,k)))
  let v (i : Fin (f%3)) : Col s d f := .inr (z (.inr i))
  have sub := fun i : Fin (f/3) => P (u i)
  have A := Pack.each sub
  rw [Fintype.card_fin] at A
  apply (A.zip (Q v)).map
  rintro S ⟨B,C⟩ H j
  obtain ⟨⟨i,k⟩|i,rfl⟩ := z.surjective j
  · exact B i H k
  · exact C H i

theorem strip_one {u : ℕ} (a : Fin s) (hs : 4≤s) (h : s=d+3*u+1) :
    ∃ k, 3*k=f*(2*s+d)+f%3 ∧ Pack k (Strip (d:=d) (f:=f) a) := by
  obtain ⟨r,ne⟩ := colors a hs
  let b := d+u*2
  have last (j : Fin (f%3) → Col s d f) :
      Pack ((f%3)*(b+1)) (fun S : Lab s d f => Owned a S → ∀ i, Done S (j i)) := by
    have sub := fun i : Fin (f%3) => solo a (r 0) (fun e => ne ⟨0,e.symm⟩) h (j i)
    have H := Pack.each sub
    rw [Fintype.card_fin] at H
    exact H.map (fun _ B V i => B i V)
  refine ⟨_,?_,blocks a (solo_three a r ne h) last⟩
  have he : 2*s+d=3*b+2 := by unfold b;omega
  change 3*(f/3*(3*b+2)+f%3*(b+1))=_
  calc
    _ = (f/3*3+f%3)*(3*b+2)+f%3 := by ring
    _ = _ := by rw [show f/3*3+f%3=f by omega,he]

theorem strip_two {u : ℕ} (a : Fin s) (hs : 4≤s) (h : s=d+3*u+2) :
    ∃ k, 3*k≤f*(2*s+d)+2 ∧ Pack k (Strip (d:=d) (f:=f) a) := by
  obtain ⟨r,ne⟩ := colors a hs
  let b := d+u*2+1
  let e := if f%3=0 then 0 else 1
  have full (j : Fin 3 → Col s d f) :
      Pack (3*b+1) (fun S : Lab s d f => Owned a S → ∀ i, Done S (j i)) := by
    have K := twin_group a r ne h (Function.Embedding.refl _) j
    rw [Fintype.card_fin] at K
    exact K
  have last (j : Fin (f%3) → Col s d f) :
      Pack ((f%3)*b+e) (fun S : Lab s d f => Owned a S → ∀ i, Done S (j i)) := by
    by_cases hz : f%3=0
    · refine ⟨fun _ => 0,fun _ => 0,fun _ _ _ i => ?_⟩
      have : i.val < f%3 := i.isLt
      omega
    · obtain ⟨p⟩ : Nonempty (Fin (f%3) ↪ Fin 3) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_fin];omega)
      have K := twin_group a r ne h p j
      rw [Fintype.card_fin] at K
      unfold e
      rwa [if_neg hz]
  refine ⟨_,?_,blocks a full last⟩
  have he : 2*s+d=3*b+1 := by unfold b;omega
  have hB : 3*e≤f%3+2 := by unfold e;split <;> omega
  calc
    _ = (f/3*3)*(3*b+1)+(f%3)*(3*b)+3*e := by ring
    _ ≤ (f/3*3)*(3*b+1)+(f%3)*(3*b)+(f%3+2) := Nat.add_le_add_left hB _
    _ = (f/3*3+f%3)*(3*b+1)+2 := by ring
    _ = _ := by rw [show f/3*3+f%3=f by omega,he]

#print axioms strip_one
#print axioms strip_two
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
