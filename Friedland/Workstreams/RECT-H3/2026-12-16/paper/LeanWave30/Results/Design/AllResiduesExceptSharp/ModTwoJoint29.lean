import ModTwoGroups29
import Mathlib.Tactic.Abel

/-! Expand the last shared label literally as a tensor product, including
its two strips, four head entries and the external rectangle. The first
group consumes two head slots. All later groups can remove those entries
because the very same submodule already contains them. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {t d f : ℕ}

def rowColor (f : ℕ) (i : Fin d) := color (f:=f) (.inr (.inl i))
def colColor (d : ℕ) (j : Fin f) := color (d:=d) (.inr (.inr j))

def rows (g : Group d f) := Finset.univ.filter (fun i : Fin d => cluster (f:=f) (.inr (.inl i))=g)
def cols (g : Group d f) := Finset.univ.filter (fun j : Fin f => cluster (d:=d) (.inr (.inr j))=g)

def xSlot (α : Fin 5 → I) (r : Fin d → I) : Slot d f → I
  | .inl _ => α 4
  | .inr (.inl i) => r i
  | .inr (.inr j) => α (ax (colColor d j))

def ySlot (β : Fin 5 → J) (s : Fin f → J) : Slot d f → J
  | .inl false => β 1
  | .inl true => β 2
  | .inr (.inl i) => β (byy (rowColor f i))
  | .inr (.inr j) => s j

def xSide (c : Fin 3) : Fin 5 := if c=2 then 4 else 0
def ySide (c : Fin 3) : Fin 5 := if c=1 then 1 else 2

def mixX (α : Fin 5 → I) (r : Fin d → I) (g : Group d f) :=
  two (α 0) (α 4) + ∑ i ∈ rows g, e (r i)
def mixY (β : Fin 5 → J) (s : Fin f → J) (g : Group d f) :=
  two (β 1) (β 2) + ∑ j ∈ cols g, e (s j)

theorem sum_slots (α : Fin 5 → I) (β : Fin 5 → J) (r : Fin d → I) (s : Fin f → J)
    (g : Group d f) (w : Fin 3 → ℂ) :
    (∑ i ∈ members g, cell (xSlot α r i) (ySlot β s i) w) =
    (if first d f = g then cell (α 4) (β 1) w + cell (α 4) (β 2) w else 0) +
    ((∑ i ∈ rows g, cell (r i) (β (byy (rowColor f i))) w) +
      (∑ j ∈ cols g, cell (α (ax (colColor d j))) (s j) w)) := by
  have h0 : cluster (d:=d) (f:=f) (.inl false) = first d f := Fin.ext (by change 0/3=(0:ℕ); decide)
  have h1 : cluster (d:=d) (f:=f) (.inl true) = first d f := Fin.ext (by change 1/3=(0:ℕ); decide)
  simp only [members,rows,cols,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_bool,
    h0,h1,xSlot,ySlot]
  split <;> abel

theorem expand_rows (β : Fin 5 → J) (r : Fin d → I) (g : Group d f) (w : Fin 3 → ℂ) :
    ten (∑ i ∈ rows g, e (r i)) (two (β 1) (β 2)) w =
      (∑ i ∈ rows g, cell (r i) (β (byy (rowColor f i))) w) +
      (∑ i ∈ rows g, cell (r i) (β (ySide (rowColor f i))) w) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ rows g, ten (e (r i)) (two (β 1) (β 2)) w := by
      funext z
      simp only [ten,Finset.sum_apply,Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      funext z
      by_cases h : rowColor f i=1 <;> simp only [cell,ten,two,Pi.add_apply,byy,ySide,h,ite_true,ite_false] <;> ring

theorem expand_cols (α : Fin 5 → I) (s : Fin f → J) (g : Group d f) (w : Fin 3 → ℂ) :
    ten (two (α 0) (α 4)) (∑ j ∈ cols g, e (s j)) w =
      (∑ j ∈ cols g, cell (α (ax (colColor d j))) (s j) w) +
      (∑ j ∈ cols g, cell (α (xSide (colColor d j))) (s j) w) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ cols g, ten (two (α 0) (α 4)) (e (s j)) w := by
      funext z
      simp only [ten,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      funext z
      by_cases h : colColor d j=2 <;> simp only [cell,ten,two,Pi.add_apply,ax,xSide,h,ite_true,ite_false] <;> ring

theorem expand_mix (α : Fin 5 → I) (β : Fin 5 → J) (r : Fin d → I) (s : Fin f → J)
    (g : Group d f) (w : Fin 3 → ℂ) :
    ten (mixX α r g) (mixY β s g) w =
      (cell (α 0) (β 1) w + cell (α 0) (β 2) w) +
      (cell (α 4) (β 1) w + cell (α 4) (β 2) w) +
      ten (∑ i ∈ rows g, e (r i)) (two (β 1) (β 2)) w +
      ten (two (α 0) (α 4)) (∑ j ∈ cols g, e (s j)) w +
      ∑ i ∈ rows g, ∑ j ∈ cols g, cell (r i) (s j) w := by
  have rect : (∑ i ∈ rows g, ∑ j ∈ cols g, cell (r i) (s j) w) =
      ten (∑ i ∈ rows g, e (r i)) (∑ j ∈ cols g, e (s j)) w := by
    funext z
    simp only [cell,ten,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [rect]
  funext z
  simp only [cell,ten,mixX,mixY,two,Pi.add_apply]
  ring

theorem joint_fill (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (p : Fin 5 ↪ Fin t)
    (α : Fin 5 → I) (β : Fin 5 → J) (r : Fin d → I) (s : Fin f → J)
    (left : ∀ i : Slot d f, cell (xSlot α r i) (ySlot β s i) (moment (p (ax (color i)))) ∈ S)
    (right : ∀ i : Slot d f, cell (xSlot α r i) (ySlot β s i) (moment (p (byy (color i)))) ∈ S)
    (old1 : ∀ w, cell (α 0) (β 1) w ∈ S) (old2 : ∀ w, cell (α 0) (β 2) w ∈ S)
    (sideR : ∀ i w, cell (r i) (β (ySide (rowColor f i))) w ∈ S)
    (sideC : ∀ j w, cell (α (xSide (colColor d j))) (s j) w ∈ S)
    (outer : ∀ i j w, cell (r i) (s j) w ∈ S)
    (prod : ∀ (g : Group d f) w, ten (mixX α r g) (mixY β s g) w ∈ S) :
    ∀ (i : Slot d f) w, cell (xSlot α r i) (ySlot β s i) w ∈ S := by
  have fill (g : Group d f)
      (already : first d f ≠ g → ∀ w, cell (α 4) (β 1) w + cell (α 4) (β 2) w ∈ S) :
      ∀ i ∈ members g, ∀ w, cell (xSlot α r i) (ySlot β s i) w ∈ S := by
    apply group_cells S p _ _ (unique_color g) (xSlot α r) (ySlot β s) left right
    intro w
    have R : (∑ i ∈ rows g, cell (r i) (β (ySide (rowColor f i))) w) ∈ S :=
      S.sum_mem (fun i _ => sideR i w)
    have C : (∑ j ∈ cols g, cell (α (xSide (colColor d j))) (s j) w) ∈ S :=
      S.sum_mem (fun j _ => sideC j w)
    have O : (∑ i ∈ rows g, ∑ j ∈ cols g, cell (r i) (s j) w) ∈ S :=
      S.sum_mem (fun i _ => S.sum_mem (fun j _ => outer i j w))
    have H := prod g w
    rw [expand_mix,expand_rows,expand_cols] at H
    rw [sum_slots]
    have rest := S.add_mem (S.add_mem (S.add_mem (old1 w) (old2 w)) (S.add_mem R C)) O
    by_cases h : first d f=g
    · rw [if_pos h]
      apply (S.add_mem_iff_left rest).mp
      convert H using 1
      abel
    · rw [if_neg h]
      apply (S.add_mem_iff_left (S.add_mem rest (already h w))).mp
      convert H using 1
      abel
  have initial := fill (first d f) (fun h => False.elim (h rfl))
  have h0 (w) : cell (α 4) (β 1) w ∈ S :=
    initial (.inl false) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (by change 0/3=(0:ℕ); decide)⟩) w
  have h1 (w) : cell (α 4) (β 2) w ∈ S :=
    initial (.inl true) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (by change 1/3=(0:ℕ); decide)⟩) w
  intro i w
  exact fill (cluster i) (fun _ z => S.add_mem (h0 z) (h1 z))
    i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩) w

#print axioms sum_slots
#print axioms expand_mix
#print axioms joint_fill
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
