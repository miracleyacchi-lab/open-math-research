import PencilTriCore

namespace RectangularH3.ShortPencil.Tri

noncomputable section

def lo : Bool → Fin 3
  | false => 0
  | true => 1

def hi : Bool → Fin 3
  | false => 1
  | true => 2

def skip (j : Fin 3) : Fin 7 := ⟨j.val,by have := j.isLt; omega⟩

def cut (m : Fin 3) (q : Fin 2) (i : Fin 3) : Fin 7 :=
  let n := 3*q.val+i.val
  ⟨n+(if m.val≤n then 1 else 0),by
    dsimp [n]
    have := q.isLt
    have := i.isLt
    split <;> omega⟩

theorem cut_cover : ∀ (m : Fin 3) (i : Fin 7), i≠skip m → ∃ q j, i=cut m q j := by
  decide +kernel

theorem cut_ne : ∀ (m : Fin 3) (q : Fin 2) (i j : Fin 3), i≠j → cut m q i≠cut m q j := by
  decide +kernel

theorem skip_ne : ∀ (i j : Fin 3), i≠j → skip i≠skip j := by decide +kernel

theorem lo_ne_hi : ∀ b : Bool, lo b ≠ hi b := by decide +kernel

def two {I : Type*} [DecidableEq I] (i j : I) : I → ℂ := e i+e j

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {d : ℕ}

theorem chain_all (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin 3 → I) (β : Fin 3 → J)
    (mark : Fin 3 → Fin 7) (hne : Function.Injective mark)
    (single : ∀ i, cell (α i) (β i) (moment (mark i)) ∈ S)
    (pair : ∀ b w, cell (α (lo b)) (β (lo b)) w + cell (α (hi b)) (β (hi b)) w ∈ S) :
    ∀ i w, cell (α i) (β i) w ∈ S := by
  intro i w
  have H := chain S (α 0) (α 1) (α 2) (β 0) (β 1) (β 2)
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (hne h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (hne h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (hne h))
    (single 0) (single 1) (single 2) (pair false) (pair true) w
  fin_cases i
  · exact H.1
  · exact H.2.1
  · exact H.2.2

/-- Fill the entire 7-by-(3d) exterior strip. Two rows of pair labels per
triple and two final rectangular transfers per three-column group suffice. -/
theorem full_strip (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin 7 → I) (β : Fin d × Fin 3 → J)
    (own : ∀ i j, cell (α i) (β j) (moment i)∈S)
    (prod : ∀ (j : Fin d × Fin 3) (q : Fin 2) (b : Bool) w,
      ten (two (α (cut j.2 q (lo b))) (α (cut j.2 q (hi b)))) (e (β j)) w ∈ S)
    (cross : ∀ k b w,
      ten (two (α (skip (lo b))) (α (skip (hi b))))
        (two (β (k,lo b)) (β (k,hi b))) w∈S) :
    ∀ i j w, cell (α i) (β j) w∈S := by
  have part (j : Fin d × Fin 3) (i : Fin 7) (h : i≠skip j.2) (w : Fin 3 → ℂ) :
      cell (α i) (β j) w∈S := by
    obtain ⟨q,p,rfl⟩ := cut_cover _ _ h
    apply chain_all S (fun p => α (cut j.2 q p)) (fun _ => β j) (fun p => cut j.2 q p)
      (fun i j h => by by_contra! hne; exact cut_ne _ _ _ _ hne h) (fun _ => own _ _) _ p
    intro b w
    convert prod j q b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  have diagonal (k : Fin d) (m : Fin 3) (w : Fin 3 → ℂ) :
      cell (α (skip m)) (β (k,m)) w ∈ S := by
    apply chain_all S (fun i => α (skip i)) (fun i => β (k,i)) skip
      (fun i j h => by by_contra! hne; exact skip_ne _ _ hne h) (fun _ => own _ _) _ m
    intro b w
    have h := S.add_mem
      (part (k,hi b) (skip (lo b)) (skip_ne _ _ (lo_ne_hi b)) w)
      (part (k,lo b) (skip (hi b)) (skip_ne _ _ (lo_ne_hi b).symm) w)
    apply (S.add_mem_iff_left h).mp
    convert cross k b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  intro i j w
  by_cases h : i=skip j.2
  · rw [h]; exact diagonal j.1 j.2 w
  · exact part j i h w

#print axioms full_strip
end
end RectangularH3.ShortPencil.Tri
