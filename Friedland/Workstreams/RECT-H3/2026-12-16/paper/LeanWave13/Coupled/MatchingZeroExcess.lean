import MatchingCyclic
import MatchingEZeroGlue
import MatchingJointDonor
import MatchingSliceBudget
import MatchingCovers

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
open RectangularH3.MatchingCaseThree

variable {a b c r q t d : ℕ}

noncomputable def cyclicLayout (hq : q<c) : CoupledLayout c q := by
  letI : NeZero c := ⟨by omega⟩
  exact ⟨edgePermutation hq,receiver_unique hq,fun i g => receiver_ne_donor hq g i⟩

theorem assemblyDonor_eq_joint (A : Fin t ⊕ Fin q × Fin t ↪ Fin r) (u : Fin t) :
    assemblyDonorMatrix (a:=a) (b:=b) A u = Joint.jointDMatrix A u := by
  ext i j
  rcases j with l|⟨k,l|_⟩ <;> simp [assemblyDonorMatrix, Joint.jointDMatrix,eq_comm]

/-- Sliced matching case 3 with zero excess. All receiver and donor tests
hold simultaneously for one set of actual factors, with the chart columns
lifted to a single genuine perturbed tangent sum. -/
theorem zero_excess_grid (hq : q<c) (ht : t=q*d+1) (ha : a=t+d+1)
    (hb : t+q*t≤b) (hslots : c*t≤r) (hbudget : (a-t)*(b-(t+q*t))≤r-(t+q*t)) :
    GridSpan a b c r := by
  classical
  let E := cyclicLayout hq
  obtain ⟨Q⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  apply grid_of_zero_excess_charts E Q
  · intro g
    exact exterior_chart (multiBlock E Q g) (by omega) hb hbudget
  · intro g u
    rw [assemblyDonor_eq_joint]
    exact Joint.joint_witness (multiDonorBlock E Q g) u ht ha

theorem zero_excess_grid_first_axis (hq : q<a) (ht : t=q*d+1) (hb : b=t+d+1)
    (hc : t+q*t≤c) (hslots : a*t≤r) (hbudget : (b-t)*(c-(t+q*t))≤r-(t+q*t)) :
    GridSpan a b c r := by
  apply swap_first
  apply swap_last
  exact zero_excess_grid hq ht hb hc hslots hbudget

#print axioms zero_excess_grid_first_axis
end RectangularH3.Boundary.Matching
