import FortyEightSplitCost
import FortyEightIncidenceExit

/-! FORTYEIGHT mixed exit from actual post-limit incidence data.
No intermediate dimensions of column codes or supports are supplied. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b q q₀ a₀ r n N ρ E H : ℕ}

/-- The mixed condition at a point using just integer dimensions of
the outside set, the coefficient rank, and the moving plane. -/
def PointTest (n b q₀ a₀ H N ρ : ℕ) (scale Kmax Budget : ℝ) : Prop :=
  MixedTest (n+1) (distinctProb (n+1) b)
    (gain (n+1) b ((B n q₀ a₀ : ℝ) / B (n+1) q₀ a₀)
      (B (n+1) q₀ a₀) H N / scale)
    (cost (n+1) b Kmax H / scale)
    (ρ / scale) (Budget / (b * (ρ : ℝ)))

theorem split_exit
    (P : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (S : Submodule ℂ (Fin b → Fin a → ℂ))
    (owner : Fin N → Fin b) (x : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ)
    (hbase : NoMixed P q) (hq : q₀ ≤ q) (ha : a₀ ≤ a)
    (ht : ∀ j, splitCut S j ≤ P j) (hp : ∑ j, finrank ℂ (P j) = E) (he : E+r = a*b)
    (hsplit : Split S) (hdim : finrank ℂ S = r+H)
    (h : UnitTight A) (hn : 0 < N) (hr : 0 < ρ)
    {Kmax Budget scale : ℝ} (hk : 0 ≤ Kmax) (hs : 0 < scale)
    (hB : 0 < B (n+1) q₀ a₀)
    (heval : OutsideEvaluation owner x (fun j => P j ⊓ splitCut S j)
      (cutSize P (splitCut S)) Kmax (n+1))
    (hi : (finrank ℂ (incidence S x A) : ℝ) ≤ Budget)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax Budget) : False := by
  have hdata := incidence_mixed_data P (splitCut S) S owner x A h
    (by simpa using hn) (by simpa using hr) heval (splitCut_vanishes S P) hi
  have hρ : dimR (LinearMap.range A.mulVecLin) = ρ := by
    unfold dimR
    rw [(tight_frame_projection A h).1, Fintype.card_fin]
  have hpos : 0 < dimR (LinearMap.range A.mulVecLin) := hρ.symm ▸ (by exact_mod_cast hr)
  apply hbase q₀ hq a₀ ha n N hn owner x _ _ Kmax Budget scale hpos hs hB hk _ hdata
  rw [hρ, splitCut_cost S P hsplit hdim ht hp he]
  exact htest

#print axioms split_exit
end
end RectangularH3.FortyEight
