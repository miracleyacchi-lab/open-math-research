import ShearThreeHead34
import ShearStrip33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f l : ℕ}
def Tail3 {d : ℕ} (j : Fin l → Col 3 d f) (S : Lab 3 d f) :=
  Owned 0 S → (∀ i m w, cell i (y m) w ∈ S) ∧ (∀ i, Done S (j i))

theorem left1 (j : Fin l → Col 3 1 f) (e : l≤2) :
    ∃ k, 3*k≤10+l*7+2 ∧ Pack k (Tail3 j) := by
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl|rfl|rfl
  · have P := Pack.each (fun b => Stub.single (debt1 (f:=f) b))
    rw [Fintype.card_bool] at P
    refine ⟨4,by decide,((first_head (f:=f)).zip P).map ?_⟩
    rintro S ⟨u,v⟩ H
    exact ⟨u H v,fun i => Fin.elim0 i⟩
  · refine ⟨6,by decide,((first_head (f:=f)).zip (relay_both (j 0))).map ?_⟩
    rintro S ⟨u,v⟩ H
    exact ⟨u H (v H).1,fun i => by rw [Subsingleton.elim i 0];exact (v H).2⟩
  refine ⟨8,by decide,((first_head (f:=f)).zip
    ((relay_one (j 0) false).zip (relay_one (j 1) true))).map ?_⟩
  rintro S ⟨u,v,z⟩ H
  constructor
  · apply u H
    rintro (_|_)
    · exact (v H).1
    exact (z H).1
  intro i
  fin_cases i
  · exact (v H).2
  exact (z H).2

theorem left2 (j : Fin l → Col 3 2 f) (e : l≤2) :
    ∃ k, 3*k≤14+l*8+2 ∧ Pack k (Tail3 j) := by
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with rfl|rfl|rfl
  · refine ⟨5,by decide,((second_head (f:=f)).zip (Stub.single debt2)).map ?_⟩
    rintro S ⟨u,v⟩ H
    exact ⟨u H v,fun i => Fin.elim0 i⟩
  · have P := solo (u:=0) 0 1 (by decide) (by decide) (j 0)
    refine ⟨8,by decide,((second_head (f:=f)).zip ((Stub.single debt2).zip P)).map ?_⟩
    rintro S ⟨u,v,z⟩ H
    exact ⟨u H v,fun i => by rw [Subsingleton.elim i 0];exact z H⟩
  have P := relay_two (fun b => j (ix b))
  refine ⟨10,by decide,((second_head (f:=f)).zip P).map ?_⟩
  rintro S ⟨u,v⟩ H
  refine ⟨u H (v H).1,?_⟩
  intro i
  fin_cases i
  · exact (v H).2 false
  exact (v H).2 true

#print axioms left1
#print axioms left2
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
