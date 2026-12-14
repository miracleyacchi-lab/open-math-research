import PairedPaths
/-! The shift used for the three right moments, in the very same basis
as the pair pencil. The last column is free separately on every path. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks
noncomputable section
set_option maxHeartbeats 3000000
variable {I : Type} [Fintype I] [DecidableEq I] {s : I → ℕ}

def matShift (v : I → Positions s) : Matrix (Output s) (Output s) ℂ :=
  fun p q => terminalShift v (along s q.1 q.2.val) p.1 p.2

omit [Fintype I] in
theorem along_eq (q p : Output s) :
    along s q.1 q.2.val p.1 p.2 = if p=q then 1 else 0 := by
  have iff : (q.1=p.1 ∧ q.2.val=p.2.val) ↔ p=q := by
    rcases q with ⟨i,u⟩
    rcases p with ⟨j,w⟩
    constructor
    · rintro ⟨rfl,h⟩
      rw [show u=w from Fin.ext h]
    · intro h
      cases h
      exact ⟨rfl,rfl⟩
  exact if_congr iff rfl rfl

theorem shift_selector (v : I → Positions s) :
    matShift v*selector (low s) = selector (high s) := by
  ext p q
  rw [right_select,matShift]
  change terminalShift v (along s q.1 q.2.val) p.1 p.2 = _
  rw [step_along v q.1 q.2.val q.2.isLt]
  exact along_eq (high s q) p

def start (s : I → ℕ) (i : I) : Output s := ⟨i,0⟩

theorem early_columns (v : I → Positions s) (i : I) (k : ℕ) (hk : k ≤ s i)
    (p : Output s) :
    (matShift v ^ k) p (start s i) = along s i k p.1 p.2 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    exact (along_eq (start s i) p).symm
  | succ k ih =>
    let q : Output s := ⟨i,⟨k,by omega⟩⟩
    have eq (j : Output s) : (matShift v ^ k) j (start s i) = if j=q then 1 else 0 :=
      (ih (by omega) j).trans (along_eq q j)
    rw [pow_succ',Matrix.mul_apply]
    simp only [eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change terminalShift v (along s i k) p.1 p.2 = _
    rw [step_along _ _ _ hk]

theorem matrix_terminal (v : I → Positions s) (t : ℕ) (i : I) (hs : s i=t+1)
    (p : Output s) :
    (matShift v ^ (t+2)*selector (low s)) p ⟨i,⟨0,by omega⟩⟩=v i p.1 p.2 := by
  let q : Output s := ⟨i,Fin.last (s i)⟩
  have eq (j : Output s) : (matShift v ^ (s i)) j (start s i) = if j=q then 1 else 0 :=
    (early_columns v i (s i) le_rfl j).trans (along_eq q j)
  rw [right_select,show t+2=s i+1 by omega,pow_succ',Matrix.mul_apply]
  change (∑ j,matShift v p j * (matShift v ^ (s i)) j (start s i))=_
  simp only [eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change terminalShift v (along s i (s i)) p.1 p.2 = _
  rw [terminal_along]
#print axioms shift_selector
#print axioms matrix_terminal
end
end ResearchVerification.Friedland.RectH2.Chain
