import DirectedHead27
import DirectedSixGraph28
import Mathlib.Tactic.Abel

namespace RectangularH3.ShortPencil.Steiner.Directed.Six
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {t : ℕ}

def patchX (α : Fin t → I) (p : Fin 6 → Fin t) : Fin 4 → I → ℂ
  | 0 => two (α (p 0)) (α (p 1))
  | 1 => two (α (p 0)) (α (p 1))
  | 2 => two (α (p 2)) (α (p 3))
  | _ => e (α (p 2)) + e (α (p 4)) + e (α (p 5))

def patchY (β : Fin t → J) (p : Fin 6 → Fin t) : Fin 4 → J → ℂ
  | 0 => two (β (p 1)) (β (p 2))
  | 1 => e (β (p 0)) + e (β (p 3)) + e (β (p 4))
  | 2 => two (β (p 0)) (β (p 5))
  | _ => two (β (p 1)) (β (p 2))

theorem patch_recover (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin t → I) (β : Fin t → J) (p : Fin 6 ↪ Fin t)
    (left : ∀ u v, cell (α (p u)) (β (p v)) (moment (p u)) ∈ S)
    (right : ∀ u v, cell (α (p u)) (β (p v)) (moment (p v)) ∈ S)
    (diag : ∀ u w, cell (α (p u)) (β (p u)) w ∈ S)
    (x04 : ∀ w, cell (α (p 0)) (β (p 4)) w ∈ S)
    (x13 : ∀ w, cell (α (p 1)) (β (p 3)) w ∈ S)
    (x35 : ∀ w, cell (α (p 3)) (β (p 5)) w ∈ S)
    (x42 : ∀ w, cell (α (p 4)) (β (p 2)) w ∈ S)
    (x51 : ∀ w, cell (α (p 5)) (β (p 1)) w ∈ S)
    (ext : ∀ l w, ten (patchX α p l) (patchY β p l) w ∈ S) :
    ∀ u v, Hole u v → ∀ w, cell (α (p u)) (β (p v)) w ∈ S := by
  let C (i j : Fin 6) (w : Fin 3 → ℂ) := cell (α (p i)) (β (p j)) w
  have ne {i j : Fin 6} (h : i≠j) : p i≠p j := p.injective.ne h
  have H0 (w : Fin 3 → ℂ) : C 0 1 w + C 0 2 w + C 1 2 w ∈ S := by
    apply (S.add_mem_iff_left (diag 1 w)).mp
    convert ext 0 w using 1
    funext z
    simp only [C,patchX,patchY,two,cell,ten,Pi.add_apply]
    ring
  have C01 (w : Fin 3 → ℂ) : C 0 1 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (0 : Fin 6)≠1)) (ne (by decide : (0 : Fin 6)≠2))
      (ne (by decide : (1 : Fin 6)≠2)) (left _ _) (right _ _) _ w
    let w := moment (p 2)
    have K02 : C 0 2 w ∈ S := right 0 2
    have K12 : C 1 2 w ∈ S := right 1 2
    apply (S.add_mem_iff_left (S.add_mem (K02) (K12))).mp
    convert H0 w using 1
    abel
  have C02 (w : Fin 3 → ℂ) : C 0 2 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (0 : Fin 6)≠2)) (ne (by decide : (0 : Fin 6)≠1))
      (ne (by decide : (2 : Fin 6)≠1)) (left _ _) (right _ _) _ w
    let w := moment (p 1)
    have K01 : C 0 1 w ∈ S := C01 w
    have K12 : C 1 2 w ∈ S := left 1 2
    apply (S.add_mem_iff_left (S.add_mem (K01) (K12))).mp
    convert H0 w using 1
    abel
  have C12 (w : Fin 3 → ℂ) : C 1 2 w ∈ S := by
    have K01 : C 0 1 w ∈ S := C01 w
    have K02 : C 0 2 w ∈ S := C02 w
    apply (S.add_mem_iff_left (S.add_mem (K01) (K02))).mp
    convert H0 w using 1
    abel
  have H1 (w : Fin 3 → ℂ) : C 0 3 w + C 1 0 w + C 1 4 w ∈ S := by
    apply (S.add_mem_iff_left (S.add_mem (S.add_mem (diag 0 w) (x04 w)) (x13 w))).mp
    convert ext 1 w using 1
    funext z
    simp only [C,patchX,patchY,two,cell,ten,Pi.add_apply]
    ring
  have C14 (w : Fin 3 → ℂ) : C 1 4 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (1 : Fin 6)≠4)) (ne (by decide : (1 : Fin 6)≠0))
      (ne (by decide : (4 : Fin 6)≠0)) (left _ _) (right _ _) _ w
    let w := moment (p 0)
    have K03 : C 0 3 w ∈ S := left 0 3
    have K10 : C 1 0 w ∈ S := right 1 0
    apply (S.add_mem_iff_left (S.add_mem (K03) (K10))).mp
    convert H1 w using 1
    abel
  have C03 (w : Fin 3 → ℂ) : C 0 3 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (0 : Fin 6)≠3)) (ne (by decide : (0 : Fin 6)≠1))
      (ne (by decide : (3 : Fin 6)≠1)) (left _ _) (right _ _) _ w
    let w := moment (p 1)
    have K10 : C 1 0 w ∈ S := left 1 0
    have K14 : C 1 4 w ∈ S := C14 w
    apply (S.add_mem_iff_left (S.add_mem (K10) (K14))).mp
    convert H1 w using 1
    abel
  have C10 (w : Fin 3 → ℂ) : C 1 0 w ∈ S := by
    have K03 : C 0 3 w ∈ S := C03 w
    have K14 : C 1 4 w ∈ S := C14 w
    apply (S.add_mem_iff_left (S.add_mem (K03) (K14))).mp
    convert H1 w using 1
    abel
  have H2 (w : Fin 3 → ℂ) : C 2 0 w + C 2 5 w + C 3 0 w ∈ S := by
    apply (S.add_mem_iff_left (x35 w)).mp
    convert ext 2 w using 1
    funext z
    simp only [C,patchX,patchY,two,cell,ten,Pi.add_apply]
    ring
  have C30 (w : Fin 3 → ℂ) : C 3 0 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (3 : Fin 6)≠0)) (ne (by decide : (3 : Fin 6)≠2))
      (ne (by decide : (0 : Fin 6)≠2)) (left _ _) (right _ _) _ w
    let w := moment (p 2)
    have K20 : C 2 0 w ∈ S := left 2 0
    have K25 : C 2 5 w ∈ S := left 2 5
    apply (S.add_mem_iff_left (S.add_mem (K20) (K25))).mp
    convert H2 w using 1
    abel
  have C25 (w : Fin 3 → ℂ) : C 2 5 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (2 : Fin 6)≠5)) (ne (by decide : (2 : Fin 6)≠0))
      (ne (by decide : (5 : Fin 6)≠0)) (left _ _) (right _ _) _ w
    let w := moment (p 0)
    have K20 : C 2 0 w ∈ S := right 2 0
    have K30 : C 3 0 w ∈ S := C30 w
    apply (S.add_mem_iff_left (S.add_mem (K20) (K30))).mp
    convert H2 w using 1
    abel
  have C20 (w : Fin 3 → ℂ) : C 2 0 w ∈ S := by
    have K25 : C 2 5 w ∈ S := C25 w
    have K30 : C 3 0 w ∈ S := C30 w
    apply (S.add_mem_iff_left (S.add_mem (K25) (K30))).mp
    convert H2 w using 1
    abel
  have H3 (w : Fin 3 → ℂ) : C 2 1 w + C 4 1 w + C 5 2 w ∈ S := by
    apply (S.add_mem_iff_left (S.add_mem (S.add_mem (diag 2 w) (x42 w)) (x51 w))).mp
    convert ext 3 w using 1
    funext z
    simp only [C,patchX,patchY,two,cell,ten,Pi.add_apply]
    ring
  have C52 (w : Fin 3 → ℂ) : C 5 2 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (5 : Fin 6)≠2)) (ne (by decide : (5 : Fin 6)≠1))
      (ne (by decide : (2 : Fin 6)≠1)) (left _ _) (right _ _) _ w
    let w := moment (p 1)
    have K21 : C 2 1 w ∈ S := right 2 1
    have K41 : C 4 1 w ∈ S := right 4 1
    apply (S.add_mem_iff_left (S.add_mem (K21) (K41))).mp
    convert H3 w using 1
    abel
  have C41 (w : Fin 3 → ℂ) : C 4 1 w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (4 : Fin 6)≠1)) (ne (by decide : (4 : Fin 6)≠2))
      (ne (by decide : (1 : Fin 6)≠2)) (left _ _) (right _ _) _ w
    let w := moment (p 2)
    have K21 : C 2 1 w ∈ S := left 2 1
    have K52 : C 5 2 w ∈ S := C52 w
    apply (S.add_mem_iff_left (S.add_mem (K21) (K52))).mp
    convert H3 w using 1
    abel
  have C21 (w : Fin 3 → ℂ) : C 2 1 w ∈ S := by
    have K41 : C 4 1 w ∈ S := C41 w
    have K52 : C 5 2 w ∈ S := C52 w
    apply (S.add_mem_iff_left (S.add_mem (K41) (K52))).mp
    convert H3 w using 1
    abel
  intro i j h w
  fin_cases i <;> fin_cases j
  all_goals first
    | exact C01 w
    | exact C02 w
    | exact C12 w
    | exact C14 w
    | exact C03 w
    | exact C10 w
    | exact C30 w
    | exact C25 w
    | exact C20 w
    | exact C52 w
    | exact C41 w
    | exact C21 w
    | (exfalso; exact (by decide : ¬ Hole _ _) h)

#print axioms patch_recover
end
end RectangularH3.ShortPencil.Steiner.Directed.Six
