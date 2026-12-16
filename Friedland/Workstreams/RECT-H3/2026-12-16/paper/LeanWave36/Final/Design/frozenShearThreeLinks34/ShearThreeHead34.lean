import ShearThreeOne34
import ShearThreeTwo34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f : ℕ}

theorem first_head : Pack 2 (fun S : Lab 3 1 f =>
    Owned 0 S → (∀ u, (debt1 u).Paid S) → ∀ i j w, cell i (y j) w ∈ S) := by
  obtain ⟨k,hk,P⟩ := ordinary (d:=1) (f:=f) (0:Fin 3) (by decide) (by decide)
  have eq : k=2 := by omega
  subst k
  apply P.map
  intro S O H V
  apply extend_head H
  rintro i (j|⟨p,b⟩)
  · exact O H i j
  rw [Subsingleton.elim p 0]
  by_cases e : i=0
  · rw [e];exact (H.own 0 b).1
  obtain ⟨z,rfl⟩ := other_color e
  exact col_paid H bc (0,b) (V b) z

def cover2 : Fin 3 ↪ Fin 2 × Bool where
  toFun i := if i=0 then (0,false) else (1,decide (i=2))
  inj' := by intro i j;fin_cases i <;> fin_cases j <;> decide

theorem second_head : Pack 4 (fun S : Lab 3 2 f =>
    Owned 0 S → debt2.Paid S → ∀ i j w, cell i (y j) w ∈ S) := by
  obtain ⟨k,hk,P⟩ := ordinary (d:=2) (f:=f) (0:Fin 3) (by decide) (by decide)
  have eq : k=2 := by omega
  subst k
  apply (P.zip (cols_three 0 bc cover2)).map
  rintro S ⟨O,X⟩ H V
  apply extend_head H
  rintro i (j|⟨p,b⟩)
  · exact O H i j
  by_cases e : i=0
  · rw [e];exact (H.own p b).1
  obtain ⟨z,rfl⟩ := other_color e
  fin_cases p <;> cases b
  · exact X H z 0
  · exact col_paid H bc (0,true) V z
  · exact X H z 1
  · exact X H z 2

#print axioms first_head
#print axioms second_head
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
