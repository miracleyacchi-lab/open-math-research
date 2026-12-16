import SkolemLaw25

/-! The companion Bose construction, with three layers and an odd number
of colours. Doubling is invertible modulo 2n+1, so there is no extra point. -/
namespace RectangularH3.ShortPencil.Steiner.Bose

open Skolem (Layer nx pv layers)
variable {n : ℕ}
abbrev Color (n : ℕ) := Fin (2*n+1)

def half (z : Color n) : Color n :=
  ⟨if z.val%2=0 then z.val/2 else z.val/2+n+1, by split <;> omega⟩

@[simp] theorem half_twice (x : Color n) : half (x+x)=x := by
  apply Fin.ext
  simp only [half,Fin.val_add_eq_ite]
  split_ifs <;> omega

@[simp] theorem twice_half (z : Color n) : half z+half z=z := by
  apply Fin.ext
  simp only [half,Fin.val_add_eq_ite]
  split_ifs <;> omega

def row (x y : Color n) : Color n := half (x+y)
def solve (x z : Color n) : Color n := z+z-x

theorem row_comm (x y : Color n) : row x y=row y x := by
  unfold row
  rw [add_comm]

@[simp] theorem row_diag (x : Color n) : row x x=x := half_twice x

@[simp] theorem row_solve (x z : Color n) : row x (solve x z)=z := by
  unfold row solve
  rw [add_sub_cancel,half_twice]

@[simp] theorem solve_row (x y : Color n) : solve x (row x y)=y := by
  unfold row solve
  rw [twice_half,add_sub_cancel_left]

abbrev Point (n : ℕ) := Color n × Layer

def cross (x y : Color n) (i : Layer) : Point n :=
  if y=x then (x,pv i) else (solve x y,i)

def op (u v : Point n) : Point n :=
  if v.2=u.2 then (if u.1=v.1 then u else (row u.1 v.1,nx u.2))
  else if v.2=nx u.2 then cross u.1 v.1 u.2 else cross v.1 u.1 v.2

theorem op_same (x y : Color n) (i : Layer) (h : x≠y) :
    op (x,i) (y,i)=(row x y,nx i) := by simp [op,h]

theorem op_up (x y : Color n) (i : Layer) :
    op (x,i) (y,nx i)=cross x y i := by simp [op]

theorem op_down (x y : Color n) (i : Layer) :
    op (x,i) (y,pv i)=cross y x (pv i) := by simp [op]

theorem op_idem (u : Point n) : op u u=u := by simp [op]

theorem op_comm (u v : Point n) : op u v=op v u := by
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  rcases layers i j with rfl|rfl|rfl
  · by_cases h : x=y
    · rw [h]
    rw [op_same _ _ _ h,op_same _ _ _ (Ne.symm h),row_comm]
  · simp [op]
  · simp [op]

def Good (u v : Point n) : Prop :=
  op u (op u v)=v ∧ op v (op u v)=u

theorem Good.flip {u v : Point n} (h : Good u v) : Good v u := by
  unfold Good
  rw [op_comm v u]
  exact And.symm h

theorem cross_row {x y : Color n} (h : x≠y) (i : Layer) :
    cross x (row x y) i=(y,i) := by
  have h' : row x y≠x := by
    intro e
    have E := solve_row x y
    rw [e] at E
    exact h (by simpa [solve] using E)
  simp [cross,h']

theorem good_same (x y : Color n) (i : Layer) : Good (x,i) (y,i) := by
  by_cases h : x=y
  · simp [Good,h,op_idem]
  unfold Good
  rw [op_same _ _ _ h,op_up,op_up,cross_row h,row_comm x y,cross_row (Ne.symm h)]
  exact ⟨rfl,rfl⟩

theorem good_up (x y : Color n) (i : Layer) : Good (x,i) (y,nx i) := by
  unfold Good
  rw [op_up]
  by_cases h : x=y
  · subst y
    simp [cross,op]
  · let z := solve x y
    have e : row x z=y := row_solve x y
    have ne : x≠z := fun hz => h (by rw [←e,hz,row_diag])
    rw [←e,cross_row ne,op_same _ _ _ ne,op_comm (_,nx i),row_comm x z,op_up,cross_row ne.symm]
    exact ⟨rfl,rfl⟩

theorem op_inv (u v : Point n) : op u (op u v)=v := by
  obtain ⟨x,i⟩ := u
  obtain ⟨y,j⟩ := v
  rcases layers i j with rfl|rfl|rfl
  · exact (good_same x y _).1
  · exact (good_up x y i).1
  · simpa only [Skolem.nx_pv] using (good_up y x (pv i)).flip.1

#print axioms op_idem
#print axioms op_comm
#print axioms op_inv
end RectangularH3.ShortPencil.Steiner.Bose
