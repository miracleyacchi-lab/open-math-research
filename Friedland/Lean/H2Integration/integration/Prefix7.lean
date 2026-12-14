import MiniRow7B0
import Quick7B1
import Quick7B2

namespace ResearchVerification.Friedland.SquareH2.GridAnchor7
open _root_.Friedland.Word.Multiplication
open _root_.Friedland.Word.Multiplication.Direct

theorem prefix_check (i : Fin 441) (hi : i.val<24) :
    MiniCell.check minor candidate i=true := by
  let j : Fin 8 := ⟨i.val%8,by omega⟩
  have h : i.val/8=0 ∨ i.val/8=1 ∨ i.val/8=2 := by omega
  rcases h with h|h|h
  · have e : address 0 j=i := by
      apply Fin.ext
      simp only [address,j]
      omega
    exact e ▸ packet0 j
  · have e : address 1 j=i := by
      apply Fin.ext
      simp only [address,j]
      omega
    exact e ▸ packet1 j
  · have e : address 2 j=i := by
      apply Fin.ext
      simp only [address,j]
      omega
    exact e ▸ packet2 j

theorem checked_entry {n : ℕ} (A : M n) (x : Fin n → ℕ) (hn : n≤2048)
    (i j : Fin n) (h : ok A x i=true) : (A * unpack x) i j = (1 : M n) i j := by
  have e := multiple n (total A x i Finset.univ) (of_decide_eq_true h) j
  rw [(raw_row A x hn i Finset.univ j).2] at e
  rw [Matrix.mul_apply]
  exact neg_add_eq_zero.mp e |>.symm

/-- All 441 columns of the product, for its first 24 rows only. -/
theorem product_prefix (i j : Fin 441) (hi : i.val<24) :
    (minor.map (Int.castRingHom (ZMod 1009)) * unpack candidate) i j =
      (1 : M 441) i j := by
  let A := minor.map (Int.castRingHom (ZMod 1009))
  have h : ok A candidate i=true := prefix_check i hi
  exact checked_entry A candidate (by decide) i j h
#print axioms product_prefix
end ResearchVerification.Friedland.SquareH2.GridAnchor7
