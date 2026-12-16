import ShearColumn34
import ShearDuo33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {d f : ℕ}

def bc : Bool ↪ Fin 3 := complement 0

def Pass (S : Lab 3 d f) (j : Col 3 d f) (p : Fin d) (u : Bool) :=
  (∀ i w, cell (.inl (bc i)) j w ∈ S) ∧ (∀ w, ten (x 0 (.inr (p,u))) (e j) w ∈ S)

theorem direct_link (j : Col 3 d f) (p : Fin d) (u : Bool) :
    Pack 2 (fun S : Lab 3 d f => Owned 0 S → Pass S j p u) := by
  let X : Row 3 d → ℂ := x 0 (.inr (p,u))
  have P : Pack 1 (fun S : Lab 3 d f => ∀ w,
      cell (.inl (bc false)) j w + cell (.inl (bc true)) j w ∈ S) := by
    refine Pack.one (two (.inl (bc false)) (.inl (bc true))) (e j) ?_
    intro S pr w
    convert pr w using 1
    funext t
    simp only [cell,ten,two,Pi.add_apply]
    ring
  have Q : Pack 1 (fun S : Lab 3 d f => ∀ w,
      cell (.inl (bc false)) j w + ten X (e j) w ∈ S) := by
    refine Pack.one (e (.inl (bc false))+X) (e j) ?_
    intro S pr w
    convert pr w using 1
    funext t
    simp only [cell,ten,Pi.add_apply]
    ring
  apply (P.zip Q).map
  rintro S ⟨P,Q⟩ H
  have A := (S.add_mem_iff_left (H.oldRow (bc true) j)).mp (P _)
  have B := (S.add_mem_iff_left (H.left (.inr (p,u)) j)).mp (Q _)
  have M := triple S (show (Sum.inl (bc false) : Owner 3 d)≠.inl (bc true) by
      exact fun h => bc.injective.ne Bool.false_ne_true (Sum.inl.inj h))
    (show (Sum.inl (bc false) : Owner 3 d)≠.inr (p,u) by simp) (by simp)
    (H.oldRow _ _) A B
  constructor
  · rintro (_|_) w
    · exact M w
    exact (S.add_mem_iff_right (M w)).mp (P w)
  exact fun w => (S.add_mem_iff_right (M w)).mp (Q w)

theorem Pass.cross {j : Col 3 d f} {p : Fin d} {u : Bool} {S : Lab 3 d f}
    (P : Pass S j p u) (v : Fin d × Bool) : ∀ w, ten (colStub (f:=f) bc v).x (e j) w ∈ S := by
  intro w
  convert S.add_mem (P.1 false w) (P.1 true w) using 1
  funext k
  simp only [colStub,cell,ten,two,Pi.add_apply]
  ring

theorem Pass.extra {j : Col 3 d f} {p : Fin d} {u : Bool} {S : Lab 3 d f}
    (P : Pass S j p u) (H : Owned 0 S) :
    cell (.inl 0) j (dir (s:=3) (.inr (p,!u))) ∈ S := by
  cases u
  · exact (S.add_mem_iff_right (P.2 _)).mp (H.second p j)
  have eq (w) : cell (.inr p) j w + cell (.inl 0) j w ∈ S := by
    convert P.2 w using 1
    funext z
    simp only [x,two,cell,ten,Pi.add_apply]
    ring
  exact (S.add_mem_iff_right (H.first p j)).mp (eq _)

theorem Pass.row {j : Col 3 d f} {p : Fin d} {u : Bool} {S : Lab 3 d f}
    (P : Pass S j p u) (A : ∀ w, cell (.inl 0) j w ∈ S) : ∀ w, cell (.inr p) j w ∈ S := by
  cases u
  · exact P.2
  intro w
  apply (S.add_mem_iff_left (A w)).mp
  convert P.2 w using 1
  funext z
  simp only [x,two,cell,ten,Pi.add_apply]
  ring

#print axioms direct_link
#print axioms Pass.extra
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
