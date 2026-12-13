import ResearchVerification.Friedland.SquareH2.ReducedCoverStripes

/-! Exact finite quantifier decomposition. Every real index occurs in
a tile; the last tile wraps only its padding. No arithmetic obligation
is omitted. Kept separate from already verified coverage modules. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedIndexChunks

def index {n c : ℕ} (hn : Nat.lt 0 n) (b : Fin c) (j : Fin 8) : Fin n :=
  ⟨(8*b.val+j.val)%n,Nat.mod_lt _ hn⟩

theorem all_of_chunks {n c : ℕ} (hn : Nat.lt 0 n) (hc : n ≤ 8 * c)
    (P : Fin n → Prop)
    (h : ∀ b : Fin c,∀ j : Fin 8,P (index hn b j)) : ∀ i,P i := by
  intro i
  let b : Fin c := ⟨i.val/8,by have hi := i.isLt; omega⟩
  let j : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  have he : index hn b j=i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%n=i.val
    rw [Nat.div_add_mod,Nat.mod_eq_of_lt i.isLt]
  simpa only [he] using h b j

#print axioms all_of_chunks
end ResearchVerification.Friedland.SquareH2.ReducedIndexChunks
