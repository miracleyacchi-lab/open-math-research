import PencilSteinerCore

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

def lo : Bool → Fin 3
  | false => 0
  | true => 1

def hi : Bool → Fin 3
  | false => 1
  | true => 2

def skip (s : ℕ) (j : Fin 3) : Fin (3*s+1) :=
  ⟨j.val%(3*s+1), Nat.mod_lt _ (by omega)⟩

theorem skip_val {s : ℕ} (hs : 0<s) (i : Fin 3) : (skip s i).val=i.val :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

def cut (s : ℕ) (m : Fin 3) (q : Fin s) (i : Fin 3) : Fin (3*s+1) :=
  let n := 3*q.val+i.val
  ⟨n+(if m.val≤n then 1 else 0),by
    dsimp [n]
    have := q.isLt
    have := i.isLt
    split <;> omega⟩

theorem cut_cover {s : ℕ} (hs : 0<s) (m : Fin 3) (i : Fin (3*s+1))
    (h : i≠skip s m) : ∃ q j, i=cut s m q j := by
  have H := i.isLt
  have hm := m.isLt
  have hn : i.val≠m.val := by
    intro he
    exact h (Fin.ext (he.trans (skip_val hs m).symm))
  by_cases hi : i.val<m.val
  · refine ⟨⟨i.val/3,by omega⟩,⟨i.val%3,by omega⟩,Fin.ext ?_⟩
    simp only [cut]
    rw [if_neg (by omega)]
    omega
  · refine ⟨⟨(i.val-1)/3,by omega⟩,⟨(i.val-1)%3,by omega⟩,Fin.ext ?_⟩
    simp only [cut]
    rw [if_pos (by omega)]
    omega

theorem cut_ne {s : ℕ} (m : Fin 3) (q : Fin s) (i j : Fin 3)
    (h : i≠j) : cut s m q i≠cut s m q j := by
  intro E
  have H := congrArg Fin.val E
  apply h
  apply Fin.ext
  by_cases P : m.val≤3*q.val+i.val <;> by_cases Q : m.val≤3*q.val+j.val <;>
    simp [cut,P,Q] at H <;> omega

theorem skip_ne {s : ℕ} (hs : 0<s) (i j : Fin 3) (h : i≠j) :
    skip s i≠skip s j := by
  intro E
  apply h
  apply Fin.ext
  simpa only [skip_val hs] using congrArg Fin.val E

theorem lo_ne_hi : ∀ b : Bool, lo b ≠ hi b := by decide +kernel

def two {I : Type*} [DecidableEq I] (i j : I) : I → ℂ := e i+e j

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {d s t : ℕ}

theorem chain_all (S : Submodule ℂ (I × J × Fin 3 → ℂ)) (α : Fin 3 → I) (β : Fin 3 → J)
    (mark : Fin 3 → Fin t) (hne : Function.Injective mark)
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
theorem full_strip (hs : 0<s) (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin (3*s+1) → I) (β : Fin d × Fin 3 → J)
    (own : ∀ i j, cell (α i) (β j) (moment i)∈S)
    (prod : ∀ (j : Fin d × Fin 3) (q : Fin s) (b : Bool) w,
      ten (two (α (cut s j.2 q (lo b))) (α (cut s j.2 q (hi b)))) (e (β j)) w ∈ S)
    (cross : ∀ k b w,
      ten (two (α (skip s (lo b))) (α (skip s (hi b))))
        (two (β (k,lo b)) (β (k,hi b))) w∈S) :
    ∀ i j w, cell (α i) (β j) w∈S := by
  have part (j : Fin d × Fin 3) (i : Fin (3*s+1)) (h : i≠skip s j.2) (w : Fin 3 → ℂ) :
      cell (α i) (β j) w∈S := by
    obtain ⟨q,p,rfl⟩ := cut_cover hs _ _ h
    apply chain_all S (fun p => α (cut s j.2 q p)) (fun _ => β j) (fun p => cut s j.2 q p)
      (fun i j h => by by_contra! hne; exact cut_ne _ _ _ _ hne h) (fun _ => own _ _) _ p
    intro b w
    convert prod j q b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  have diagonal (k : Fin d) (m : Fin 3) (w : Fin 3 → ℂ) :
      cell (α (skip s m)) (β (k,m)) w ∈ S := by
    apply chain_all S (fun i => α (skip s i)) (fun i => β (k,i)) (skip s)
      (fun i j h => by by_contra! hne; exact skip_ne hs _ _ hne h) (fun _ => own _ _) _ m
    intro b w
    have h := S.add_mem
      (part (k,hi b) (skip s (lo b)) (skip_ne hs _ _ (lo_ne_hi b)) w)
      (part (k,lo b) (skip s (hi b)) (skip_ne hs _ _ (lo_ne_hi b).symm) w)
    apply (S.add_mem_iff_left h).mp
    convert cross k b w using 1
    funext p
    simp only [two,cell,ten,Pi.add_apply]
    ring
  intro i j w
  by_cases h : i=skip s j.2
  · rw [h]; exact diagonal j.1 j.2 w
  · exact part j i h w

#print axioms full_strip
end
end RectangularH3.ShortPencil.Steiner
