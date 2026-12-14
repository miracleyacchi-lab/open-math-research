import AllProjections
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix WeightedMoments ActualPathBlocks TriangularRightChart
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
variable {I K S : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Fintype S]

/-- From the secondary anti-diagonal rank calculation to full rank of
the same matrix that also realizes the node and shared-label conditions. -/
theorem chart_of_table (l : K → ℕ) (s : I → ℕ) (t : ℕ)
    (C : K → K → ℕ → ℂ) (V : I → I → ℕ → ℂ) (hv : ∀ i j u,s j<u → V i j u=0)
    (hr : (antiTable l s t C V).rank =
      min (∑ a : K,∑ i : I, (s i-l a)) (∑ a : K,∑ i : I, (l a-s i)))
    (r : S ↪ Nodes (Output s) (Input s))
    (slots : Fintype.card (Output l) + (endpointSet l t).card ≤ Fintype.card (Input l)*2)
    (cap : (endpointSet l t).card + Fintype.card S ≤
      Fintype.card (Output l)*5 + Fintype.card (Input l)*2)
    (bad : Set ℂ) (hbad : bad.Finite) :
    let U := endpointSet l t
    ∃ (θ : ℂ) (beta : Output s → Input s → ℂ) (x : Output s → Fin 4 → ℂ)
      (z : Input s → ℂ) (A : Matrix (Nodes (Output s) (Input s)) (Nodes (Output s) (Input s)) ℂ)
      (u : Fin 2 ⊕ Sigma (OneAt U) → ℂ), θ≠0 ∧ θ∉bad ∧
      Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧ A*chart x z beta=1 ∧
      Function.Injective u ∧ (∀ i,u i≠0) ∧ (∀ n i,nodes x z n≠u i) ∧
      TriangularLeftChart.Fits (L:=Input l) (fun a => chosen U a) r (nodes x z) u ∧
      (selectedSum (leftArrays (leftData (assign U (signedColumns l t C) θ))) beta x z A u).rank =
        min (Fintype.card (Output l × Input s)) (Fintype.card (Input l × Output s)) := by
  intro U
  obtain ⟨θ,hθ,hb,hθr⟩ := paths_of_table l s t C V hv hr bad hbad
  obtain ⟨beta,x,z,A,u,hx,hn,hA,hu,hz,hdis,hfit,hfitr⟩ :=
    actual_endpoints U (signedColumns l t C) (signed_supported l t C) θ
      (fun m n w => V m n w.val) t r slots cap
  refine ⟨θ,beta,x,z,A,u,hθ,hb,hx,hn,hA,hu,hz,hdis,hfit,le_antisymm
    (le_min (Matrix.rank_le_card_width _) (Matrix.rank_le_card_height _)) ?_⟩
  rw [← hθr]
  exact hfitr
#print axioms chart_of_table
end
end ResearchVerification.Friedland.RectH2.Chain
