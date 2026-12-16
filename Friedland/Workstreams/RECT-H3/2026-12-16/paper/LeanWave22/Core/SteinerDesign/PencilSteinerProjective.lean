import PencilSteinerBinary
import PencilSteinerFamily

namespace RectangularH3.ShortPencil.Steiner
open scoped Nat

noncomputable section

abbrev Cube (j : ℕ) := Fin j → ZMod 2

theorem cube_double (j : ℕ) (x : Cube j) : x+x=0 := by
  funext i
  change x i+x i=0
  exact (by decide : ∀ y : ZMod 2, y+y=0) (x i)

theorem cube_points (j : ℕ) : Fintype.card (Point (Cube j)) = 2^j-1 := by
  classical
  let E : {x : Cube j // x=0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0,rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun x => Subsingleton.elim _ _ }
  unfold Point
  rw [Fintype.card_subtype_compl (fun x : Cube j => x=0),Fintype.card_congr E]
  simp [Cube,ZMod.card]

def binaryS : ℕ → ℕ
  | 0 => 2
  | k+1 => 4*binaryS k+2

theorem binaryS_pos (k : ℕ) : 0<binaryS k := by cases k <;> simp [binaryS]

theorem binaryS_eq (k : ℕ) : 3*binaryS k+2=2^(2*k+3) := by
  induction k with
  | zero => decide
  | succ k hk =>
    rw [show 2*(k+1)+3=(2*k+3)+2 by omega,pow_add,←hk,binaryS]
    ring

theorem binary_order (k : ℕ) : 3*binaryS k+1=2^(2*k+3)-1 := by
  have H := binaryS_eq k
  omega

theorem binary_residue (k : ℕ) : (2^(2*k+3)-1)%3=1 := by
  rw [← binary_order]; omega

def projectiveEquiv (k : ℕ) : Point (Cube (2*k+3)) ≃ Fin (3*binaryS k+1) :=
  Fintype.equivFinOfCardEq ((cube_points _).trans (binary_order k).symm)

def projectiveDesign (k : ℕ) :
    Design (3*binaryS k+1) (lines (projectiveEquiv k) (cube_double _)).card :=
  binary_design (projectiveEquiv k) (cube_double _)

theorem grid_projective (k d f n r : ℕ)
    (hmark : n*(2^(2*k+3)-1)≤r)
    (hcost : 3*((2^(2*k+3)-1+3*d)*(2^(2*k+3)-1+3*f))≤
      3*r+(2^(2*k+3)-1)*L (2^(2*k+3)-1+3*d) (2^(2*k+3)-1+3*f)) :
    GridSpan (2^(2*k+3)-1+3*d) (2^(2*k+3)-1+3*f) (3*n) r := by
  rw [← binary_order] at hmark hcost ⊢
  exact grid_design (binaryS_pos k) (projectiveDesign k) hmark hcost

/-- All odd binary projective dimensions j≥3, not a fixed head order. -/
theorem perfect_projective (k v : ℕ) :
    let a := 2^(2*k+3)-1
    let b := a+6*v
    let c := a+2+12*v
    Strict a b c ∧ (a+b+c-2)*expected a b c = a*b*c ∧
      GridSpan a b c (expected a b c) := by
  rw [← binary_order]
  exact perfect_strip_design (binaryS_pos k) (projectiveDesign k) v

#print axioms grid_projective
#print axioms perfect_projective
end
end RectangularH3.ShortPencil.Steiner
