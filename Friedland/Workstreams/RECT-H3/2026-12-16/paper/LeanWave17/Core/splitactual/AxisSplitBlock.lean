import AxisSplitLabels
import PairedTransport

/-! Unconditional disjointization for every overlap witness satisfying
the genuine ambient mark budget, with fixed row/pivot coefficients. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale
noncomputable section
variable {H S P : Type} [Fintype H] [Fintype S] [Fintype P] [DecidableEq H]
variable {a b d s R h : ℕ}

theorem disjointize (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) {p : P → Fin R} {M : H → P → ℂ}
    {g : H → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g)
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      (Fintype.card H*s).choose s ≤ R+1) :
    ∃ g' : H → S → Fin R, Function.Injective (tag g' p) ∧ Feasible a b p M g' := by
  classical
  let T := Finset.univ.filter (fun v : H → S → Fin R => Good a b p M v)
  have hm (v : H → S → Fin R) : v ∈ T ↔ Good a b p M v := by simp [T]
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image T (fun w => (used w p).card) ⟨g,(hm g).mpr hf⟩
  have hg := (hm v).mp hv
  refine ⟨v,?_,hg.1⟩
  by_contra he
  obtain ⟨w,hw,hwv⟩ := grow ha hb hR hE hp hg he hsize
  exact (not_le_of_gt hwv) (hmax w ((hm w).mpr hw))

theorem block (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) {p : P → Fin R} {M : Fin h → P → ℂ}
    {g : Fin h → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g)
    (hsize : h*Fintype.card S+Fintype.card P+(h*s).choose s ≤ R+1) :
    Block a b R (h*Fintype.card S+Fintype.card P) h := by
  classical
  obtain ⟨w,hi,x,y,hw⟩ := disjointize ha hb hR hE hp hf (by simpa using hsize)
  let idx : Fin (h*Fintype.card S+Fintype.card P) ≃ Pos (Fin h) S P :=
    Fintype.equivOfCardEq (by simp [Pos])
  intro e
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e (tag w p ∘ idx)
    e.injective (hi.comp idx.injective)
  have hmark : σ.symm ∘ (tag w p ∘ idx) = e := funext fun i => σ.symm_apply_eq.mpr (hσ i).symm
  have H := gale_relabel (Equiv.refl _) (Equiv.refl _) σ (gale_reindex idx hw)
  rw [hmark] at H
  exact ⟨_,_,_,H⟩

#print axioms disjointize
#print axioms block
end
end RectangularH3.AxisGraph.Split
