import ShearThreeLink34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f : ℕ}
def anchor (j : Col 3 1 f) : Stub 3 1 f := ⟨e (.inl 0),e j,.inl 0⟩
def debt1 (b : Bool) : Stub 3 1 f := colStub bc (0,b)
theorem Pass.done_one {j : Col 3 1 f} {u : Bool} {S : Lab 3 1 f} (P : Pass S j 0 u)
    (A : (anchor j).Paid S) : Done S j := by
  rintro (k|k)
  · by_cases e : k=0
    · rw [e];exact A
    obtain ⟨b,rfl⟩ := other_color e
    exact P.1 b
  rw [Subsingleton.elim k 0]
  exact P.row A

theorem relay_one (j : Col 3 1 f) (u : Bool) :
    Pack 3 (fun S : Lab 3 1 f => Owned 0 S → (debt1 u).Paid S ∧ Done S j) := by
  have C : Pack 1 (fun S : Lab 3 1 f => ∀ w,
      ten ((anchor j).x+(debt1 (f:=f) u).x) ((anchor j).y+(debt1 (f:=f) u).y) w ∈ S) :=
    Pack.one _ _ (fun _ h => h)
  apply ((direct_link j 0 u).zip C).map
  rintro S ⟨V,Q⟩ H
  have R := V H
  have line (w) : cell (.inl 0) j w + ten (debt1 (f:=f) u).x (debt1 (f:=f) u).y w ∈ S := by
    have B := (H.own 0 u).1 w
    have T := R.cross (0,u) w
    apply (S.add_mem_iff_left (S.add_mem B T)).mp
    convert Q w using 1
    funext k
    simp only [anchor,debt1,ten,cell,Pi.add_apply,colStub]
    ring
  have Y := (S.add_mem_iff_left (col_given H bc (0,u))).mp (line _)
  have A := triple S (show (Sum.inl 0 : Owner 3 1)≠.inr (0,!u) by simp)
    (show (Sum.inl 0 : Owner 3 1)≠.inr (0,u) by simp)
    (by cases u <;> decide) (H.oldRow 0 j) (R.extra H) Y
  exact ⟨fun w => (S.add_mem_iff_right (A w)).mp (line w),R.done_one A⟩

theorem relay_both (j : Col 3 1 f) :
    Pack 4 (fun S : Lab 3 1 f => Owned 0 S → (∀ u, (debt1 u).Paid S) ∧ Done S j) := by
  have C := Stub.star (anchor j) debt1 (by intro;exact Sum.inl_ne_inr)
    (by change (Sum.inr (0,false) : Owner 3 1)≠.inr (0,true);decide)
  apply ((direct_link j 0 false).zip C).map
  rintro S ⟨V,Q⟩ H
  have R := V H
  obtain ⟨A,B⟩ := Q (H.oldRow 0 j) (fun b => col_given H bc (0,b))
    (fun b => ⟨(H.own 0 b).1,R.cross (0,b)⟩)
  exact ⟨B,R.done_one A⟩

#print axioms relay_one
#print axioms relay_both
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
