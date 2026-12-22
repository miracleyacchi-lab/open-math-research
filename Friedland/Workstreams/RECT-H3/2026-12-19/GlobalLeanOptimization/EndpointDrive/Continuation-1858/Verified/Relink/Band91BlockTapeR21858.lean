import Band91BlockSystemR41858
import BandOneSidedCarry1818
namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem band91_block_of_carry_tape1858 {n : ℕ} (b : Fin 4)
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (outside : ∀ k : Fin 91, k.val / 24 ≠ b.val → z k = 0)
    (lo hi d : Fin (n+1) → ℕ)
    (R : ∀ r : Fin (n+1), Fin 91 → Matrix (Fin 35) (Fin (d r)) (ZMod 1009))
    (hlo : lo 0 = 24*b.val) (hhi : hi 0 = 24*b.val)
    (hStep : ∀ j : Fin n, Band91CoeffSystem1858 z →
      bandCarry1818 z (lo j.castSucc) (hi j.castSucc) (R j.castSucc) →
      bandCarry1818 z (lo j.succ) (hi j.succ) (R j.succ))
    (hTerminal : d (Fin.last n) = 0)
    (hCoverage : ∀ k : Fin 91, k.val / 24 = b.val → k.val < hi (Fin.last n)) :
    ∀ k : Fin 91, k.val / 24 = b.val → z k = 0 := by
  have hInit : bandCarry1818 z (lo 0) (hi 0) (R 0) := by
    refine ⟨0, ?_, ?_⟩
    · intro k hl hh
      rw [hlo] at hl
      rw [hhi] at hh
      omega
    · intro _ k hk
      rw [hhi] at hk
      exact outside k (by omega)
  have hAll (r : Fin (n+1)) : bandCarry1818 z (lo r) (hi r) (R r) :=
    Fin.induction hInit (fun j h => hStep j hz h) r
  obtain ⟨v, _, hv⟩ := hAll (Fin.last n)
  have hv0 : v = 0 := by
    funext i
    exact Fin.elim0 (Fin.cast hTerminal i)
  exact fun k hk => hv hv0 k (hCoverage k hk)

#print axioms band91_block_of_carry_tape1858
end RectangularH3.LowDeficit.BAND
