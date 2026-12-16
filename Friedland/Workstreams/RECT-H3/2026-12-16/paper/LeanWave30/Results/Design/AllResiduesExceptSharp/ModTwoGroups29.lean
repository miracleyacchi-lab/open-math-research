import DirectedHead27

/-! The last two head arcs are placed in the same list as every
exterior row and column. The colors of consecutive slots are
(4,1), (4,2), (0,1). Any group of at most three differently colored
cells is separated by evaluating its sum at moments 1 and 4. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

def ax (c : Fin 3) : Fin 5 := if c=2 then 0 else 4
def byy (c : Fin 3) : Fin 5 := if c=1 then 2 else 1

variable {I J U : Type*} [DecidableEq I] [DecidableEq J] {t : ℕ}

theorem group_cells (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (p : Fin 5 ↪ Fin t)
    (D : Finset U) (col : U → Fin 3)
    (inj : ∀ i ∈ D, ∀ j ∈ D, col i = col j → i=j)
    (α : U → I) (β : U → J)
    (left : ∀ i, cell (α i) (β i) (moment (p (ax (col i)))) ∈ S)
    (right : ∀ i, cell (α i) (β i) (moment (p (byy (col i)))) ∈ S)
    (prod : ∀ w, (∑ i ∈ D, cell (α i) (β i) w) ∈ S) :
    ∀ i ∈ D, ∀ w, cell (α i) (β i) w ∈ S := by
  classical
  have isolate (i : U) (hi : i ∈ D) (w)
      (all : ∀ j ∈ D, col j≠col i → cell (α j) (β j) w ∈ S) :
      cell (α i) (β i) w ∈ S := by
    have extra : (∑ j ∈ D.erase i, cell (α j) (β j) w) ∈ S := by
      apply S.sum_mem
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      exact all j hj (fun h => hne (inj j hj i hi h))
    apply (S.add_mem_iff_left extra).mp
    rw [Finset.add_sum_erase D (fun j => cell (α j) (β j) w) hi]
    exact prod w
  have ne {i j : Fin 5} (h : i≠j) : p i≠p j := p.injective.ne h
  have c1 (i) (hi : i ∈ D) (h : col i=1) (w) : cell (α i) (β i) w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (4:Fin 5)≠2))
      (ne (by decide : (4:Fin 5)≠1)) (ne (by decide : (2:Fin 5)≠1)) _ _ _ w
    · simpa [ax,h] using left i
    · simpa [byy,h] using right i
    · apply isolate i hi
      intro j _ hne
      rw [h] at hne
      simpa only [byy,if_neg hne] using right j
  have c2 (i) (hi : i ∈ D) (h : col i=2) (w) : cell (α i) (β i) w ∈ S := by
    apply three_cell S _ _ (ne (by decide : (0:Fin 5)≠1))
      (ne (by decide : (0:Fin 5)≠4)) (ne (by decide : (1:Fin 5)≠4)) _ _ _ w
    · simpa [ax,h] using left i
    · simpa [byy,h] using right i
    · apply isolate i hi
      intro j _ hne
      rw [h] at hne
      simpa only [ax,if_neg hne] using left j
  intro i hi w
  by_cases h1 : col i=1
  · exact c1 i hi h1 w
  by_cases h2 : col i=2
  · exact c2 i hi h2 w
  apply isolate i hi
  intro j hj hn
  rcases (show col j=1 ∨ col j=2 by omega) with h|h
  · exact c1 j hj h w
  · exact c2 j hj h w

abbrev Slot (d f : ℕ) := Bool ⊕ Fin d ⊕ Fin f
abbrev Group (d f : ℕ) := Fin ((d+f+4)/3)
variable {d f : ℕ}

def serial : Slot d f → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => 2+i.val
  | .inr (.inr j) => 2+d+j.val

theorem serial_lt (i : Slot d f) : serial i < d+f+2 := by
  rcases i with (b|i|j)
  all_goals try cases b
  all_goals
    simp only [serial]
    omega

theorem serial_inj : Function.Injective (serial (d:=d) (f:=f)) := by
  rintro (b|i|j) (a|u|v) h
  all_goals try cases b
  all_goals try cases a
  all_goals
    simp only [serial] at h
    first | rfl | (congr 2; apply Fin.ext; omega) | omega

def cluster (i : Slot d f) : Group d f := ⟨serial i / 3, by have := serial_lt i; omega⟩
def color (i : Slot d f) : Fin 3 := ⟨serial i % 3,by omega⟩
def first (d f : ℕ) : Group d f := ⟨0,by omega⟩
def members (g : Group d f) := Finset.univ.filter (fun i : Slot d f => cluster i=g)

theorem unique_color (g : Group d f) :
    ∀ i ∈ members g, ∀ j ∈ members g, color i=color j → i=j := by
  intro i hi j hj h
  have hc := congrArg Fin.val h
  have hg := congrArg Fin.val ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  simp only [color,cluster] at hc hg
  exact serial_inj (by omega)

#print axioms group_cells
#print axioms unique_color
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
