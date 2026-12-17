import PaperArcNormalize87
import PaperProjectedDerivative87

/-! If a genuine family supplies regular arcs for the actual derivative,
a rank-size set of physical coordinate outputs has no polynomial relation.
This is a bridge theorem; the existence of actual rank-stratum arcs must
be justified separately in applications. -/
namespace RectangularH3.Paper
open Matrix
open scoped Polynomial Matrix
variable {K I J : Type} [Field K] [Infinite K] [Fintype I] [Fintype J]

theorem physical_projection_dominant87 (M : Matrix I J K)
    (S : Set (I → K)) (b : I → K)
    (arcs : ∀ v : J → K, ∃ (n : I → K[X]) (d : K[X]),
       d.eval 0 ≠ 0 ∧ (∀ i, (n i).eval 0 = 0) ∧
       (∀ i, (n i).derivative.eval 0 / d.eval 0 = (M *ᵥ v) i) ∧
       ∀ t, d.eval t ≠ 0 → (fun i => (n i).eval t / d.eval t + b i) ∈ S) :
    ∃ r : Fin M.rank ↪ I, ∀ p : MvPolynomial (Fin M.rank) K, p ≠ 0 →
      ∃ y ∈ S, MvPolynomial.eval (fun i => y (r i)) p ≠ 0 := by
  obtain ⟨r,hr⟩ := projected_derivative_surj87 M
  let T : Set (Fin M.rank → K) := (fun y : I → K => fun i => y (r i)) '' S
  have hT : PaperDominance57.ArcDirections T (fun i => b (r i)) := by
    apply regular_arcs_directions87
    intro u
    obtain ⟨v,hv⟩ := hr u
    obtain ⟨n,d,hd,h0,h1,hS⟩ := arcs v
    refine ⟨fun i => n (r i),d,hd,fun i => h0 (r i),fun i => ?_,fun t ht => ?_⟩
    · exact (h1 (r i)).trans (congrFun hv i)
    · exact ⟨_,hS t ht,rfl⟩
  refine ⟨r,fun p hp => ?_⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hq⟩ := PaperDominance57.separates hT p hp
  exact ⟨y,hy,hq⟩

#print axioms physical_projection_dominant87
end RectangularH3.Paper
