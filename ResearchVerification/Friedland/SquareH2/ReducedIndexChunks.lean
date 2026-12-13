import ResearchVerification.Friedland.SquareH2.ReducedCoverStripes

/-! Exact finite quantifier decomposition. Every real index occurs in
a tile; the last tile wraps only its padding. No arithmetic obligation
is omitted. Kept separate from already verified coverage modules. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedIndexChunks

def index {m c : ℕ} (hm : 0<m) (b : Fin c) (j : Fin 8) : Fin m :=
  ⟨(8*b.val+j.val)%m,Nat.mod_lt _ hm⟩

theorem all_of_chunks {m c : ℕ} (hm : 0<m) (hc : m≤8*c)
    (P : Fin m → Prop)
    (h : ∀ b : Fin c,∀ j : Fin 8,P (index hm b j)) : ∀ i,P i := by
  intro i
  let b : Fin c := ⟨i.val/8,by have hi := i.isLt; omega⟩
  let j : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  have he : index hm b j=i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%m=i.val
    rw [Nat.div_add_mod,Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using h b j

#print axioms all_of_chunks
end ResearchVerification.Friedland.SquareH2.ReducedIndexChunks
