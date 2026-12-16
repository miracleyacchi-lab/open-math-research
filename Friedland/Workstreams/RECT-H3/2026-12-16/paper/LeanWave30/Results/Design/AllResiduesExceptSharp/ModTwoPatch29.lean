import DirectedHead27

/-! A triangular substitute for the three projected 15×15 inverses.
Four ordinary exterior labels on a fixed five-node patch supply twelve
of its fourteen cross arcs.  The remaining two arcs (4,1),(4,2) share
one group with the first exterior limb. All nodes may have arbitrary
distinct moment parameters. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {t : ℕ}

def patchX (α : Fin 5 → I) : Fin 4 → I → ℂ
  | 0 => two (α 0) (α 3)
  | 1 => two (α 0) (α 1)
  | 2 => two (α 2) (α 4)
  | _ => two (α 2) (α 3)

def patchY (β : Fin 5 → J) : Fin 4 → J → ℂ
  | 0 => two (β 0) (β 4)
  | 1 => two (β 3) (β 4)
  | 2 => two (β 0) (β 3)
  | _ => e (β 1) + e (β 2) + e (β 4)

theorem three_slots (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (a c f : I) (b d g : J) {x y z u v : Fin t}
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (huv : u≠v) (hux : u≠x) (hvx : v≠x)
    (ax : cell a b (moment x) ∈ S) (ay : cell a b (moment y) ∈ S)
    (cx : cell c d (moment x) ∈ S) (fu : cell f g (moment u) ∈ S)
    (fv : cell f g (moment v) ∈ S) (cz : cell c d (moment z) ∈ S)
    (all : ∀ w, cell a b w + cell c d w + cell f g w ∈ S) :
    (∀ w, cell a b w ∈ S) ∧ (∀ w, cell c d w ∈ S) ∧ (∀ w, cell f g w ∈ S) := by
  have third := three_cell S _ _ huv hux hvx fu fv
    ((S.add_mem_iff_right (S.add_mem ax cx)).mp (all (moment x)))
  have rest (w) := (S.add_mem_iff_left (third w)).mp (all w)
  have first := three_cell S _ _ hxy hxz hyz ax ay
    ((S.add_mem_iff_left cz).mp (rest (moment z)))
  exact ⟨first,fun w => (S.add_mem_iff_right (first w)).mp (rest w),third⟩

def Need (i j : Fin 5) : Prop :=
  i≠j ∧ (3 ≤ i.val ∨ 3 ≤ j.val) ∧ ¬ (i=4 ∧ (j=1 ∨ j=2))

instance (i j : Fin 5) : Decidable (Need i j) := by unfold Need; infer_instance

theorem recover_patch (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin 5 → I) (β : Fin 5 → J) (p : Fin 5 ↪ Fin t)
    (left : ∀ u v, cell (α u) (β v) (moment (p u)) ∈ S)
    (right : ∀ u v, cell (α u) (β v) (moment (p v)) ∈ S)
    (diag : ∀ u w, cell (α u) (β u) w ∈ S)
    (back : ∀ j w, cell (α 2) (β j) w ∈ S ∨ 2<j.val)
    (prod : ∀ l w, ten (patchX α l) (patchY β l) w ∈ S) :
    ∀ u v, Need u v → ∀ w, cell (α u) (β v) w ∈ S := by
  have ne {i j : Fin 5} (h : i≠j) : p i≠p j := p.injective.ne h
  obtain ⟨C04,C30,C34⟩ := three_slots S (α 0) (α 3) (α 3) (β 4) (β 0) (β 4)
    (ne (by decide : (0:Fin 5)≠4)) (ne (by decide : (0:Fin 5)≠3)) (ne (by decide : (4:Fin 5)≠3))
    (ne (by decide : (3:Fin 5)≠4)) (ne (by decide : (3:Fin 5)≠0)) (ne (by decide : (4:Fin 5)≠0))
    (left _ _) (right _ _) (right _ _) (left _ _) (right _ _) (left _ _) (by
      intro w
      apply (S.add_mem_iff_left (diag 0 w)).mp
      convert prod 0 w using 1
      funext z; simp only [patchX,patchY,two,cell,ten,Pi.add_apply]; ring)
  obtain ⟨C03,C13,C14⟩ := three_slots S (α 0) (α 1) (α 1) (β 3) (β 3) (β 4)
    (ne (by decide : (3:Fin 5)≠0)) (ne (by decide : (3:Fin 5)≠1)) (ne (by decide : (0:Fin 5)≠1))
    (ne (by decide : (1:Fin 5)≠4)) (ne (by decide : (1:Fin 5)≠3)) (ne (by decide : (4:Fin 5)≠3))
    (right _ _) (left _ _) (right _ _) (left _ _) (right _ _) (left _ _) (by
      intro w
      apply (S.add_mem_iff_left (C04 w)).mp
      convert prod 1 w using 1
      funext z; simp only [patchX,patchY,two,cell,ten,Pi.add_apply]; ring)
  obtain ⟨C23,C43,C40⟩ := three_slots S (α 2) (α 4) (α 4) (β 3) (β 3) (β 0)
    (ne (by decide : (3:Fin 5)≠2)) (ne (by decide : (3:Fin 5)≠4)) (ne (by decide : (2:Fin 5)≠4))
    (ne (by decide : (4:Fin 5)≠0)) (ne (by decide : (4:Fin 5)≠3)) (ne (by decide : (0:Fin 5)≠3))
    (right _ _) (left _ _) (right _ _) (left _ _) (right _ _) (left _ _) (by
      intro w
      apply (S.add_mem_iff_left ((back 0 w).resolve_right (by decide))).mp
      convert prod 2 w using 1
      funext z; simp only [patchX,patchY,two,cell,ten,Pi.add_apply]; ring)
  obtain ⟨C31,C32,C24⟩ := three_slots S (α 3) (α 3) (α 2) (β 1) (β 2) (β 4)
    (ne (by decide : (3:Fin 5)≠1)) (ne (by decide : (3:Fin 5)≠2)) (ne (by decide : (1:Fin 5)≠2))
    (ne (by decide : (2:Fin 5)≠4)) (ne (by decide : (2:Fin 5)≠3)) (ne (by decide : (4:Fin 5)≠3))
    (left _ _) (right _ _) (left _ _) (left _ _) (right _ _) (right _ _) (by
      intro w
      apply (S.add_mem_iff_left
        (S.add_mem (S.add_mem ((back 1 w).resolve_right (by decide)) (diag 2 w)) (C34 w))).mp
      convert prod 3 w using 1
      funext z; simp only [patchX,patchY,two,cell,ten,Pi.add_apply]; ring)
  intro i j h w
  fin_cases i <;> fin_cases j
  all_goals first
    | exact C04 w
    | exact C30 w
    | exact C34 w
    | exact C03 w
    | exact C13 w
    | exact C14 w
    | exact C23 w
    | exact C43 w
    | exact C40 w
    | exact C31 w
    | exact C32 w
    | exact C24 w
    | (exfalso; exact (by decide : ¬ Need _ _) h)

#print axioms three_slots
#print axioms recover_patch
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
