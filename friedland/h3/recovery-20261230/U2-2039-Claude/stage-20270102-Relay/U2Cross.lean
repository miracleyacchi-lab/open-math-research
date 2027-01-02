import U2Traffic
namespace RectangularH3.U2Jan.LowLayout
open Boundary CentralPlan CentralCycle Compact Relay.Plan
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 46000
set_option Elab.async false
variable {a b t : ℕ}

def number (a b t : ℕ) (i j : Fin a) : ℕ :=
  if j=A i then cutAt a b t i else (instanceTable a b t).d i.val-cutAt a b t i

/-- At most 64 pairs of group indices, with no point or matrix enumeration. -/
def PairOK (a b t : ℕ) : Prop :=
  ∀ i j : Fin a, arc i j → arc j i →
    b+number a b t i j+number a b t j i ≤
        count59 (rank0 a b t) i+count59 (rank0 a b t) j

instance (a b t : ℕ) : Decidable (PairOK a b t) := by unfold PairOK;infer_instance

theorem pair_grid (w : Active a b t) (test : PairOK a b t) : Goal a b t := by
  apply gridPairs w
  apply (corrected w).by_flux
  intro i j ij ji
  have r := test i j ij ji
  rw [←width w i,←width w j] at r
  exact r

theorem vacuous (lo : 7≤a) (hi : a≤8) : PairOK a b t :=
  fun i j ij ji => (no_reverse lo hi i j ij ji).elim

theorem five : GridSpan 5 2001 2675 (expected 5 2001 2675) :=
  pair_grid (a:=5) (b:=2001) (t:=671) ⟨by unfold Core;decide +kernel,by decide⟩ (by decide +kernel)

theorem six : GridSpan 6 2001 2673 (expected 6 2001 2673) :=
  pair_grid (a:=6) (b:=2001) (t:=668) ⟨by unfold Core;decide +kernel,by decide⟩ (by decide +kernel)

theorem strict_test :
    (Active 5 2001 667 ∧ ¬PairOK 5 2001 667) ∧ (Active 6 2001 667 ∧ ¬PairOK 6 2001 667) := by
  exact ⟨⟨⟨by unfold Core;decide +kernel,by decide⟩,by decide +kernel⟩,
    ⟨⟨by unfold Core;decide +kernel,by decide⟩,by decide +kernel⟩⟩

#print axioms pair_grid
#print axioms five
#print axioms six
#print axioms strict_test
end
end RectangularH3.U2Jan.LowLayout
