import ThirdG9StepBEvenNativeStock0945
import ThirdG9StepBWholeCount0922
import ThirdG9StepBWholeTrace1012

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

variable {J F : Type*} [DecidableEq J] [Fintype F]

/-- In one literal bin from the common trace, charge two partial
ends and at most one special block before counting whole ordinary
blocks. Empty placeholders never contribute a donor candidate. -/
theorem g9_whole_trace_candidates1012 (wt : J → ℕ) (cap n : ℕ) (hcap0 : 0<cap)
    (B : F → Finset J) (special l r : Finset J) (whole : List (Finset J))
    (hB : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hCap : ∀ d, ∑ j∈B d,wt j≤cap)
    (hSpecial : (∑ j∈special,wt j)≤cap)
    (hL : (∑ j∈l,wt j)≤cap) (hR : (∑ j∈r,wt j)≤cap)
    (hTag : ∀ b∈whole, b=∅ ∨ b=special ∨ ∃ d,B d=b)
    (hMass : (n+3)*cap≤∑ j∈l∪(g9DonorUnion0922 whole∪r),wt j) :
    ∃ candidate : Finset F, n≤candidate.card ∧
      (∀ d∈candidate, B d⊆l∪(g9DonorUnion0922 whole∪r)) := by
  classical
  let candidate := Finset.univ.filter (fun d => B d∈whole)
  let V := candidate.biUnion B
  have hsub : g9DonorUnion0922 whole ⊆ special∪V := by
    intro j hj
    obtain ⟨b,hb,hj⟩ := (g9_mem_donor_union_iff0945 _ _).mp hj
    rcases hTag b hb with rfl|rfl|⟨d,rfl⟩
    · exact (Finset.notMem_empty j hj).elim
    · exact Finset.mem_union_left _ hj
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hj⟩)
  have hV : (∑ j∈V,wt j)≤candidate.card*cap := by
    unfold V
    rw [Finset.sum_biUnion (fun i _ j _ h => hB h)]
    calc
      (∑ d∈candidate,∑ j∈B d,wt j) ≤ ∑ _d∈candidate,cap :=
        Finset.sum_le_sum (fun d _ => hCap d)
      _ = candidate.card*cap := by simp
  have hW := (Finset.sum_le_sum_of_subset (f:=wt) hsub).trans
    ((g9_stock_union_mass_add0922 wt special V).trans (Nat.add_le_add hSpecial hV))
  have hAll := (g9_stock_union_mass_add0922 wt l (g9DonorUnion0922 whole∪r)).trans
    (Nat.add_le_add hL ((g9_stock_union_mass_add0922 wt (g9DonorUnion0922 whole) r).trans
      (Nat.add_le_add hW hR)))
  have hmul : (n+3)*cap≤(candidate.card+3)*cap := by
    simp only [Nat.add_mul] at hMass ⊢
    have hh := hMass.trans hAll
    omega
  have hcard := (Nat.mul_le_mul_right_iff hcap0).mp hmul
  refine ⟨candidate,by omega,?_⟩
  intro d hd j hj
  exact Finset.mem_union_right _ (Finset.mem_union_left _
    (g9_donor_mem_union0922 j (B d) whole hj (Finset.mem_filter.mp hd).2))

end
end RectangularH3.ThirdG9
