import SkolemRows25

/-! Skolem triples on one extra point and three copies of a 2n-colour
set. In the distinct-colour case the explicit inverse of a row solves the
cross-layer pair. On the diagonal the missing pairs lie either in a vertical
triple of a low colour or in a triple through the extra point. -/
namespace RectangularH3.ShortPencil.Steiner.Skolem

abbrev Layer := Fin 3
def nx (i : Layer) := i+1
def pv (i : Layer) := i+2

theorem layers : ∀ i j : Layer, j=i ∨ j=nx i ∨ j=pv i := by decide
@[simp] theorem nx_pv : ∀ i, nx (pv i)=i := by decide
@[simp] theorem pv_nx : ∀ i, pv (nx i)=i := by decide
@[simp] theorem nx_nx : ∀ i, nx (nx i)=pv i := by decide
@[simp] theorem pv_pv : ∀ i, pv (pv i)=nx i := by decide
@[simp] theorem ne_nx : ∀ i, i≠nx i := by decide
@[simp] theorem nx_ne : ∀ i, nx i≠i := by decide
@[simp] theorem ne_pv : ∀ i, i≠pv i := by decide
@[simp] theorem pv_ne : ∀ i, pv i≠i := by decide
@[simp] theorem pv_ne_nx : ∀ i, pv i≠nx i := by decide

abbrev Point (n : ℕ) := Option (Color n × Layer)
variable {n : ℕ}
def pt (x : Color n) (i : Layer) : Point n := some (x,i)

def through (x : Color n) (i : Layer) : Point n :=
  pt (mate x) (if Low x then pv i else nx i)

def cross (x y : Color n) (i : Layer) : Point n :=
  if y=row x x then (if Low x then pt x (pv i) else none) else pt (solve x y) i

def op : Point n → Point n → Point n
  | none, none => none
  | some (x,i), none | none, some (x,i) => through x i
  | some (x,i), some (y,j) =>
      if j=i then (if x=y then pt x i else pt (row x y) (nx i))
      else if j=nx i then cross x y i else cross y x j

theorem op_same (x y : Color n) (i : Layer) (h : x≠y) :
    op (pt x i) (pt y i)=pt (row x y) (nx i) := by simp [op,pt,h]

theorem op_up (x y : Color n) (i : Layer) :
    op (pt x i) (pt y (nx i))=cross x y i := by simp [op,pt]

theorem op_down (x y : Color n) (i : Layer) :
    op (pt x i) (pt y (pv i))=cross y x (pv i) := by simp [op,pt]

theorem op_idem (u : Point n) : op u u=u := by
  rcases u with _|⟨x,i⟩
  · rfl
  · simp [op,pt]

theorem op_comm (u v : Point n) : op u v=op v u := by
  rcases u with _|⟨x,i⟩ <;> rcases v with _|⟨y,j⟩ <;> try rfl
  change op (pt x i) (pt y j) = op (pt y j) (pt x i)
  rcases layers i j with rfl|rfl|rfl
  · by_cases h : x=y
    · rw [h]
    rw [op_same _ _ _ h,op_same _ _ _ (Ne.symm h),row_comm]
  · rw [op_up]
    simp [op,pt]
  · rw [op_down]
    simp [op,pt]

def Good (u v : Point n) : Prop :=
  op u (op u v)=v ∧ op v (op u v)=u

theorem Good.flip {u v : Point n} (h : Good u v) : Good v u := by
  unfold Good
  rw [op_comm v u]
  exact And.symm h

theorem cross_low {x : Color n} (h : Low x) (i : Layer) :
    cross x x i=pt x (pv i) := by simp [cross,row_diag,h]

theorem cross_high {x : Color n} (h : ¬Low x) (i : Layer) :
    cross x (mate x) i=none := by simp [cross,row_diag,h]

theorem good_none (x : Color n) (i : Layer) : Good none (pt x i) := by
  change op none (through x i)=pt x i ∧ op (pt x i) (through x i)=none
  by_cases h : Low x
  · have h' : ¬Low (mate x) := by simp [h]
    rw [through,if_pos h,op_down]
    constructor
    · change through (mate x) (pv i)=_
      simp [through,h]
    · simpa only [mate_mate] using cross_high h' (pv i)
  · rw [through,if_neg h,op_up,cross_high h]
    change through (mate x) (nx i)=_ ∧ _
    simp [through,h]

variable [NeZero n]

theorem cross_row {x y : Color n} (h : x≠y) (i : Layer) :
    cross x (row x y) i=pt y i := by
  have h' : row x y≠row x x := fun e => h.symm (row_inj x e)
  simp [cross,h']

theorem good_same (x y : Color n) (i : Layer) : Good (pt x i) (pt y i) := by
  by_cases h : x=y
  · simp [Good,h,op_idem]
  unfold Good
  rw [op_same _ _ _ h,op_up,op_up,cross_row h,row_comm x y,cross_row (Ne.symm h)]
  exact ⟨rfl,rfl⟩

theorem good_up (x y : Color n) (i : Layer) : Good (pt x i) (pt y (nx i)) := by
  unfold Good
  rw [op_up]
  by_cases h : y=row x x
  · rw [row_diag] at h
    by_cases l : Low x
    · rw [if_pos l] at h
      subst y
      rw [cross_low l,op_down,cross_low l,pv_pv,←nx_nx i,op_up,cross_low l,pv_nx]
      exact ⟨rfl,rfl⟩
    · rw [if_neg l] at h
      subst y
      rw [cross_high l]
      change through x i=_ ∧ through (mate x) (nx i)=_
      simp [through,l]
  · let z := solve x y
    have e : row x z=y := row_solve x y
    have ne : x≠z := fun hz => h (by rw [←e,hz])
    rw [←e,cross_row ne,op_same _ _ _ ne,op_comm (pt _ (nx i)),row_comm x z,op_up,
      cross_row ne.symm]
    exact ⟨rfl,rfl⟩

theorem op_inv (u v : Point n) : op u (op u v)=v := by
  rcases u with _|⟨x,i⟩ <;> rcases v with _|⟨y,j⟩
  · rfl
  · exact (good_none y j).1
  · exact (good_none x i).flip.1
  · change op (pt x i) (op (pt x i) (pt y j))=pt y j
    rcases layers i j with rfl|rfl|rfl
    · exact (good_same x y _).1
    · exact (good_up x y i).1
    · simpa only [nx_pv] using (good_up y x (pv i)).flip.1

#print axioms op_idem
#print axioms op_comm
#print axioms op_inv
end RectangularH3.ShortPencil.Steiner.Skolem
