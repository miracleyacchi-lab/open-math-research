import TailPlusGrid

namespace RectangularH3.OneSided.Many.TailPlus
noncomputable section

abbrev Q3 := Tail (Fin 1)

def tailColor3 : Q3 → Fin 3
  | .inl i => ⟨i.val,by have := i.isLt;omega⟩
  | .inr _ => 2

def tailIndex3 (d : Fin 3) : Q3 :=
  if d=0 then .inl 0 else if d=1 then .inl 1 else .inr 0

theorem indexColor3 (d : Fin 3) : tailColor3 (tailIndex3 d) = d := by
  fin_cases d <;> decide +kernel

def group3 {n : ℕ} : Wide 3 n (Fin 1) → Fin 3 :=
  Sum.elim group tailColor3

def mark3 {n : ℕ} : Labels (Wide 3 n (Fin 1)) 3 → Bucket 3 :=
  Sum.elim (Sum.elim Prod.fst (Sum.elim Sum.inl (fun _ => .inl 0)))
    (fun j => .inr ((Offset.prev 3).symm j))

def routes3 {n : ℕ} (h : 3 ≤ 2*n) :
    ∀ k : Bucket 3, Route h k (group3 (n:=n)) mark3
  | .inl u => {
      owner := .inr (.inl u)
      extra := some (.inr (.inl u))
      extraKind := Or.inl rfl
      extraPair := rfl
      recvSafe := fun _ => by simp
      donorSafe := fun _ => by simp
      send := ⟨fun _ => .inr 0,fun _ _ _ => Subsingleton.elim _ _⟩
      color := ⟨fun _ => 2,fun _ _ _ => Subsingleton.elim _ _⟩
      colors := fun _ => rfl
      extraMarked := fun _ => rfl
      ownerSafe := fun _ => by simp }
  | .inr j => {
      owner := .inl (Offset.reserve h j)
      extra := none
      extraKind := Or.inr rfl
      extraPair := by simp [group3,mark3,pick,Offset.reserve_group]
      recvSafe := fun i e => Offset.reserve_no_recv h j i (Sum.inl.inj e.symm)
      donorSafe := fun r e => Offset.reserve_no_donor h j r (Sum.inl.inj e.symm)
      send := ⟨fun _ => tailIndex3 (Offset.prev 3 j),fun _ _ _ => Subsingleton.elim _ _⟩
      color := ⟨fun _ => Offset.prev 3 j,fun _ _ _ => Subsingleton.elim _ _⟩
      colors := fun _ => indexColor3 _
      extraMarked := fun _ => by
        change Sum.inr ((Offset.prev 3).symm (Offset.prev 3 j)) = Sum.inr j
        rw [Equiv.symm_apply_apply]
      ownerSafe := fun _ => by simp }

theorem third_gap_three_from_thirteen (b : ℕ) (hb : 13≤b) (hd : b%5=3) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  have he : b = 5*(b/5)+3 := by omega
  have hn : 0<b/5 := by omega
  have h : 3 ≤ 2*(b/5) := by omega
  have hh := slices hn h group3 mark3 (fun _ => rfl) (fun _ _ => rfl) (routes3 h)
  change GridSpan 4 b (b+3+2) (expected 4 b (b+3+2))
  rw [(long_rank_iff b 3 (by omega)).mpr (by omega),he]
  simpa only [Fintype.card_fin] using hh

#print axioms third_gap_three_from_thirteen
end
end RectangularH3.OneSided.Many.TailPlus
