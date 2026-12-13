import Diagonal

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack

open CompleteCoverage LiteralParameterGlue SquareWidthAnchors

local instance stackPrime : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def Entry (a m : ℕ) : Prop :=
  2 ≤ a ∧ ∃ q h k : ℕ, m=q*2+h ∧ expected a m=q*a+k ∧
  ∃ D : Data ℤ a q h k, ∃ w : Fin q → Fin a → ℤ,
    Nonempty (Certificate (mapData (Int.castRingHom (ZMod 1009)) D)
      (fun b i => (w b i : ZMod 1009)))

def Entries : Prop :=
  ∀ i : Fin 107, Entry (literal[i.val]?.getD (0,0)).1 (literal[i.val]?.getD (0,0)).2

theorem entry_grid {a m : ℕ} (U : Entry a m) : BoundedSquare a m := by
  obtain ⟨ha,_,_,_,hm,hr,D,w,⟨C⟩⟩ := U
  exact bounded ha hm hr D w C

theorem grids (U : Entries) :
    ∀ i : Fin 107, BoundedSquare (literal[i.val]?.getD (0,0)).1 (literal[i.val]?.getD (0,0)).2 :=
  fun i => entry_grid (U i)

end ResearchVerification.Friedland.SquareH2.DiagonalStack
