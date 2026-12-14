import RectCoordinates
/-! §5: one quartic chart for three powers in the spectral basis.
The left matrices remain fixed throughout the separation of nodes. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments PoleQuartic PoleFinitePerturbation
noncomputable section
set_option maxHeartbeats 2500000
variable {A G B L : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
  [DecidableEq B] [DecidableEq L]

def spectralSum (M : Fin 3 → G → A → ℂ) (η : B → ℂ)
    (E : B → L → ℂ) (t : ℕ) : Matrix (G × B) (A × L) ℂ :=
  fun q p => ∑ i : Fin 3, M i q.1 p.1 * (η q.2 ^ (![0,1,t+2] i) * E q.2 p.2)

theorem three_powers (M : Fin 3 → G → A → ℂ) (η : B → ℂ) (hη : ∀ b, η b ≠ 0)
    (E : B → L → ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i, lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ),
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (spectralSum M η E t).rank ≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : Fin 3,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  let a (b : B) (i : Fin 3) := η b ^ (![0,1,t+2] i)
  have ha (b : B) (i : Fin 3) : a b i ≠ 0 := pow_ne_zero _ (hη b)
  obtain ⟨f,beta,hf,hd,hval⟩ := coalesced_right_prescription 3 (by decide) le_rfl
    lam hl hl0 z0 hz a ha E ∅ Set.finite_empty
  have hfl (b : B) (i : Fin 3) : (f b).eval (lam i)≠0 := by
    rw [(hf b).2.2.1 i]
    exact div_ne_zero (hl0 i) (mul_ne_zero (sub_ne_zero.mpr (hz i)) (ha b i))
  have hzero (b : B) : (f b).eval 0 ≠ 0 := (hf b).2.2.2.1 0 (by simp)
  have hz' (b : B) : (f b).eval z0 ≠ 0 := (hf b).2.2.2.1 z0 (by simp)
  have hm : repairMatrix M f lam beta (fun _ => z0)=spectralSum M η E t := by
    ext q p
    exact Finset.sum_congr rfl fun i _ => congrArg (M i q.1 p.1 * ·) (hval q.2 p.2 i)
  refine ⟨beta,?_⟩
  rw [← hm]
  exact actual_rank_of_coalesced M f lam beta z0 hz0 hz
    (fun b => (hf b).1) (fun b => (hf b).2.1) (fun b => (hf b).2.2.2.2)
    hzero hfl hz' hd
#print axioms three_powers
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
