import FourthGapPalette

namespace RectangularH3.OneSided.Many.TailPlus.Fourth
noncomputable section

def firstTwo : Fin 2 → Bucket 4 := Sum.inl

def ord3 : Q 1 → Bucket 4 := Sum.elim firstTwo (fun _ => .inr 0)
def dep3 (d : Fin 4) : Bucket 4 := .inr ((Offset.prev 4).symm d)

theorem prev_nonzero_lt (j : Fin 4) (hj : j≠0) :
    (Offset.prev 4 j).val<3 := by
  fin_cases j <;> first | exact (hj rfl).elim | decide +kernel

def send3 (j : Fin 4) (hj : j≠0) : Q 1 :=
  tailIndex3 ⟨(Offset.prev 4 j).val,prev_nonzero_lt j hj⟩

theorem send3_col (j : Fin 4) (hj : j≠0) :
    palette (send3 j hj) = Offset.prev 4 j := by
  have hh : ∀ d : Fin 3, (palette (tailIndex3 d)).val=d.val := by decide +kernel
  exact Fin.ext (hh ⟨(Offset.prev 4 j).val,prev_nonzero_lt j hj⟩)

def routes3 {n : ℕ} (h : 4≤2*n) :
    ∀ k : Bucket 4, Route h k (extendGroup (n:=n) (palette (t:=1))) (extendMark ord3 dep3)
  | .inl i => ordRoute h palette ord3 dep3 (.inl i) (fun _ => .inr 0)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp)
  | .inr j => by
    by_cases hj : j=0
    · subst j
      exact ordRoute h palette ord3 dep3 (.inr 0) (fun _ => .inl 0)
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp)
    · refine depRoute h palette ord3 dep3 j (fun _ => send3 j hj)
        (fun _ _ _ => Subsingleton.elim _ _) ?_ ?_
      · simp [dep3]
      · intro i
        rw [send3_col]
        simp [dep3]

theorem fourth_gap_three (b : ℕ) (hb : 13≤b) (hd : b%6=3) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have h : 4≤2*(b/6) := by omega
  have he : b=6*(b/6)+2+1 := by omega
  exact route_grid b hb he h palette ord3 dep3 (routes3 h)

#print axioms fourth_gap_three
end
end RectangularH3.OneSided.Many.TailPlus.Fourth
