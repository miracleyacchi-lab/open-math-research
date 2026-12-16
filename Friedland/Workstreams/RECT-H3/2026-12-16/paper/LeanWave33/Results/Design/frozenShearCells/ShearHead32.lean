import ShearChart32
import ModTwoBase29
import SkolemDesign25

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ}

def Head (a : Fin s) (S : Lab s d f) :=
  Owned a S → ∀ i j w, cell (.inl i) (y (.inl j)) w ∈ S

theorem ordinary (a : Fin s) (hs : 3≤s) (h : s%3≠2) :
    ∃ k, 3*k=s*(s-1) ∧ Pack k (Head (d:=d) (f:=f) a) := by
  by_cases h0 : s%3=0
  · obtain ⟨m,rfl⟩ : ∃ m, s=3*m := ⟨s/3,by omega⟩
    let α : Fin (3*m) → Row (3*m) d := Sum.inl
    let β : Fin (3*m) → Col (3*m) d f := fun j => y (.inl j)
    obtain ⟨K,F,X,Y,hk,head⟩ := ModTwo.old_head (by omega : 0<m) α β
    let : Fintype K := F
    refine ⟨Fintype.card K,hk,Pack.ofType rfl X Y ?_⟩
    intro S prod H
    exact head S H.oldRow H.oldCol (fun i => H.diag (.inl i)) prod
  by_cases h4 : s%6=4
  · obtain ⟨m,rfl⟩ : ∃ m, s=Directed.size m := ⟨s/6,by unfold Directed.size; omega⟩
    let D := evenBundle m
    let α : Fin (Directed.size m) → Row (Directed.size m) d := Sum.inl
    let β : Fin (Directed.size m) → Col (Directed.size m) d f := fun j => y (.inl j)
    refine ⟨2*slots m,D.budget,Pack.ofType (T:=Fin (slots m) × Bool)
      (by simp [Nat.mul_comm]) (xHead D α) (yHead D β) ?_⟩
    intro S prod H
    exact Directed.full_head D S α β H.oldRow H.oldCol (fun i => H.diag (.inl i)) prod
  obtain ⟨m,rfl⟩ : ∃ m, s=3*(2*m)+1 := ⟨s/6,by omega⟩
  obtain ⟨u,⟨D⟩⟩ := Skolem.design (by omega : 0<m)
  let α : Fin (3*(2*m)+1) → Row (3*(2*m)+1) d := Sum.inl
  let β : Fin (3*(2*m)+1) → Col (3*(2*m)+1) d f := fun j => y (.inl j)
  refine ⟨2*u,D.budget,Pack.ofType (T:=Fin u × Bool) (by simp [Nat.mul_comm])
    (fun l => lineX D α l.1 l.2) (fun l => lineY D β l.1) ?_⟩
  intro S prod H
  exact Steiner.full_head D S α β H.oldRow H.oldCol (fun i => H.diag (.inl i)) (fun i b => prod (i,b))

#print axioms ordinary
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
