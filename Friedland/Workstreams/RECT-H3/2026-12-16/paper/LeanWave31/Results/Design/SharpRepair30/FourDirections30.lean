import DirectedHead27

/-! Four actual moment directions.  A product spanning a pair of cells
with disjoint endpoints separates those two cells.  Two signed products
on a disjoint 2×2 rectangle supply both diagonals. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section

variable {t : ℕ}

def mark (i : Fin t) (k : Fin 4) : ℂ := (i.val:ℂ)^k.val

theorem four_dirs {i j k l : Fin t}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (w : Fin 4 → ℂ) :
    ∃ x y z u : ℂ, w=x • mark i+y • mark j+z • mark k+u • mark l := by
  let A : ℂ := i.val
  let B : ℂ := j.val
  let C : ℂ := k.val
  let D : ℂ := l.val
  have ne {a b : Fin t} (h : a≠b) : ((b.val:ℂ)-a.val) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply h
    exact Fin.ext (by exact_mod_cast e.symm)
  let u := (w 3-(A+B+C)*w 2+(A*B+A*C+B*C)*w 1-A*B*C*w 0)/((D-A)*(D-B)*(D-C))
  let z := (w 2-(A+B)*w 1+A*B*w 0-u*((D-A)*(D-B)))/((C-A)*(C-B))
  let y := (w 1-A*w 0-z*(C-A)-u*(D-A))/(B-A)
  let x := w 0-y-z-u
  have H : y*(B-A)=w 1-A*w 0-z*(C-A)-u*(D-A) := div_mul_cancel₀ _ (ne hij)
  have G : z*((C-A)*(C-B))=w 2-(A+B)*w 1+A*B*w 0-u*((D-A)*(D-B)) :=
    div_mul_cancel₀ _ (mul_ne_zero (ne hik) (ne hjk))
  have F : u*((D-A)*(D-B)*(D-C))=w 3-(A+B+C)*w 2+(A*B+A*C+B*C)*w 1-A*B*C*w 0 :=
    div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (ne hil) (ne hjl)) (ne hkl))
  refine ⟨x,y,z,u,?_⟩
  funext r
  fin_cases r
  · simp [mark,x]; ring
  · change w 1=x*A^1+y*B^1+z*C^1+u*D^1
    dsimp only [x]
    linear_combination -H
  · change w 2=x*A^2+y*B^2+z*C^2+u*D^2
    dsimp only [x]
    linear_combination -G - (A+B)*H
  · change w 3=x*A^3+y*B^3+z*C^3+u*D^3
    dsimp only [x]
    linear_combination -F - (A+B+C)*G - (A^2+A*B+B^2)*H

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem four_cell (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (a : I) (b : J)
    {i j k l : Fin t} (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hi : cell a b (mark i) ∈ S) (hj : cell a b (mark j) ∈ S)
    (hk : cell a b (mark k) ∈ S) (hl : cell a b (mark l) ∈ S)
    (w : Fin 4 → ℂ) : cell a b w ∈ S := by
  obtain ⟨x,y,z,u,rfl⟩ := four_dirs hij hik hil hjk hjl hkl w
  convert S.add_mem (S.add_mem (S.add_mem (S.smul_mem x hi) (S.smul_mem y hj))
    (S.smul_mem z hk)) (S.smul_mem u hl) using 1
  funext v
  simp only [cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem separate (S : Submodule ℂ (I × J × Fin 4 → ℂ))
    (a c : I) (b d : J) {i j k l : Fin t}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l)
    (hi : cell a b (mark i) ∈ S) (hj : cell a b (mark j) ∈ S)
    (hk : cell c d (mark k) ∈ S) (hl : cell c d (mark l) ∈ S)
    (prod : ∀ w, cell a b w + cell c d w ∈ S) :
    (∀ w, cell a b w ∈ S) ∧ (∀ w, cell c d w ∈ S) := by
  have first := four_cell S a b hij hik hil hjk hjl hkl hi hj
    ((S.add_mem_iff_left hk).mp (prod _)) ((S.add_mem_iff_left hl).mp (prod _))
  exact ⟨first,fun w => (S.add_mem_iff_right (first w)).mp (prod w)⟩

def sign (a b : I) (z : Bool) : I → ℂ := if z then e a-e b else e a+e b

theorem rectangle (S : Submodule ℂ (I × J × Fin 4 → ℂ)) (α : Fin t → I) (β : Fin t → J)
    {a b c d : Fin t} (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (left : ∀ i j, cell (α i) j (mark i) ∈ S)
    (right : ∀ i j, cell i (β j) (mark j) ∈ S)
    (prod : ∀ z w, ten (sign (α a) (α b) z) (sign (β c) (β d) z) w ∈ S) :
    ((∀ w, cell (α a) (β c) w ∈ S) ∧ (∀ w, cell (α b) (β d) w ∈ S)) ∧
    ((∀ w, cell (α a) (β d) w ∈ S) ∧ (∀ w, cell (α b) (β c) w ∈ S)) := by
  constructor
  · apply separate S _ _ _ _ hac hab had hbc.symm hcd hbd (left _ _) (right _ _) (left _ _) (right _ _)
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.add_mem (prod false w) (prod true w)) using 1
    funext q
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring
  · apply separate S _ _ _ _ had hab hac hbd.symm hcd.symm hbc (left _ _) (right _ _) (left _ _) (right _ _)
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.sub_mem (prod false w) (prod true w)) using 1
    funext q
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring

#print axioms four_dirs
#print axioms separate
#print axioms rectangle
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
