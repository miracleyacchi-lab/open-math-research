import ShearThreeLink34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f : ℕ}
def debt2 : Stub 3 2 f := colStub bc (0,true)
def ix (b : Bool) : Fin 2 := if b then 1 else 0
def arm (j : Col 3 2 f) (b : Bool) : Stub 3 2 f :=
  ⟨e (.inr (ix b)),e j,.inr (ix b,false)⟩

theorem Pass.done_two {j : Col 3 2 f} {b : Bool} {S : Lab 3 2 f}
    (P : Pass S j (ix (!b)) false) (H : Owned 0 S) (A : (arm j b).Paid S) : Done S j := by
  have both (i : Fin 2) : ∀ w, cell (.inr i) j w ∈ S := by
    have X : i=ix b ∨ i=ix (!b) := by fin_cases i <;> cases b <;> decide
    rcases X with rfl|rfl
    · exact A
    exact P.2
  have second (i : Fin 2) := (S.add_mem_iff_right (both i _)).mp (H.second i j)
  have B := triple S (show (Sum.inl 0 : Owner 3 2)≠.inr (0,true) by simp)
    (show (Sum.inl 0 : Owner 3 2)≠.inr (1,true) by simp)
    (by decide) (H.oldRow 0 j) (second 0) (second 1)
  rintro (k|k)
  · by_cases e : k=0
    · rw [e];exact B
    obtain ⟨b,rfl⟩ := other_color e
    exact P.1 b
  exact both k

theorem relay_two (j : Bool → Col 3 2 f) :
    Pack 6 (fun S : Lab 3 2 f => Owned 0 S → debt2.Paid S ∧ ∀ i, Done S (j i)) := by
  have C := Stub.star (debt2 (f:=f)) (fun b => arm (j b) b)
    (by intro b;change (Sum.inr (0,true) : Owner 3 2)≠.inr (ix b,false);simp)
    (by change (Sum.inr (0,false) : Owner 3 2)≠.inr (1,false);decide)
  have Q := Pack.each (fun b : Bool => direct_link (j b) (ix (!b)) false)
  rw [Fintype.card_bool] at Q
  apply (Q.zip C).map
  rintro S ⟨V,Q⟩ H
  obtain ⟨A,B⟩ := Q (col_given H bc (0,true)) (fun b => H.first _ _)
    (fun b => ⟨(V b H).cross (0,true),H.head _ _ (H.own 0 true).1⟩)
  exact ⟨A,fun b => (V b H).done_two H (B b)⟩

#print axioms relay_two
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
