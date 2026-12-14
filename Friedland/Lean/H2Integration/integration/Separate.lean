import RectCoordinates
import CauchyInterpolation

/-! Shared-pole structured repair §3 for floor zero.
All four roots in each group are separated along a single line. -/
namespace ResearchVerification.Friedland.RectH2.FourierPoles
open FourierMatching Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {a g u d m : ℕ}

theorem separate (L : Fin (m+1) → Fin g → Fin a → ℂ)
    (lam : Fin (m+1) → ℂ) (z : Fin d → ℂ) (beta : Fin u → Fin d → ℂ)
    (hn : ∀ i,lam i ≠ 0) (hi : Function.Injective z)
    (hz : ∀ l,z l ≠ 0) (hd : ∀ l i,z l ≠ lam i) :
    ∃ x : Fin u → Fin 4 → ℂ,
      Function.Injective (TriangularRightChart.nodes x z) ∧
      (∀ n,TriangularRightChart.nodes x z n ≠ 0) ∧
      (∀ n i,TriangularRightChart.nodes x z n ≠ lam i) ∧
      (chart L lam z beta 0).rank ≤ (chart L lam z beta x).rank := by
  classical
  let w := Fintype.equivFin (Fin u × Fin 4)
  let slope := fun y => ((w y).val : ℂ)+1
  have hs : Function.Injective slope := by
    intro i j e
    apply w.injective
    apply Fin.ext
    exact_mod_cast add_right_cancel (show ((w i).val : ℂ)+1=((w j).val : ℂ)+1 from e)
  have hnz (y) : slope y ≠ 0 := by
    unfold slope
    exact_mod_cast Nat.succ_ne_zero (w y).val
  let x := fun (t : ℂ) (b : Fin u) (k : Fin 4) => t*slope (b,k)
  have x0 : x 0 = 0 := by funext b k; simp [x]
  have cx (b k) : Continuous (fun t => x t b k) := continuous_id.mul continuous_const
  have ce (b) (r : ℂ) :
      Continuous (fun t => (Lagrange.nodal Finset.univ (x t b)).eval r) := by
    simp only [Lagrange.eval_nodal]
    exact continuous_finsetProd _ fun k _ => continuous_const.sub (cx b k)
  let A := fun t => chart L lam z beta (x t)
  have ca : ContinuousAt A 0 := by
    apply continuousAt_pi.mpr
    rintro ⟨j,b⟩
    apply continuousAt_pi.mpr
    rintro ⟨k,l⟩
    unfold A chart
    apply tendsto_finsetSum
    intro i _
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.div
    · exact continuousAt_const.mul (ce b (z l)).continuousAt
    · exact continuousAt_const.mul (ce b (lam i)).continuousAt
    · refine mul_ne_zero (sub_ne_zero.mpr (hd l i)) ?_
      rw [x0]
      exact Lagrange.eval_nodal_not_at_node (fun _ _ => hn i)
  have good (r : ℂ) (hr : r ≠ 0) :
      ∀ᶠ t in 𝓝 (0:ℂ), ∀ b k, x t b k ≠ r := by
    exact eventually_all.mpr fun b => eventually_all.mpr fun k =>
      (cx b k).continuousAt.eventually_ne (by rw [x0];exact hr.symm)
  have gl := eventually_all.mpr fun l => good (z l) (hz l)
  have gp := eventually_all.mpr fun i => good (lam i) (hn i)
  obtain ⟨t,ht,⟨hl,hp⟩,hr⟩ := PoleFinitePerturbation.exists_nonzero_rank A ca (gl.and gp)
  refine ⟨x t,?_,?_,?_,?_⟩
  · rintro ⟨b,k⟩ ⟨c,l⟩ e
    rcases b with b|b <;> rcases c with c|c
    · have he : (b,k)=(c,l) := hs (mul_left_cancel₀ ht e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rfl
    · exact (hl c b k e).elim
    · exact (hl b c l e.symm).elim
    · have hbc : b=c := hi e
      subst c
      have hkl : k=l := Subsingleton.elim (α:=Fin 1) _ _
      subst l
      rfl
  · rintro ⟨b|b,k⟩
    · exact mul_ne_zero ht (hnz _)
    · exact hz b
  · rintro ⟨b|b,k⟩ i
    · exact hp i b k
    · exact hd b i
  · simpa only [A,x0] using hr
#print axioms separate
end
end ResearchVerification.Friedland.RectH2.FourierPoles
