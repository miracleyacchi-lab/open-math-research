import SixOneD1ClusterMinor
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix

/-- Every group uses one shared set of middle and speed variables. A
different specialization may certify that each individual determinant is
a nonzero polynomial, but the output is a *single* common specialization.
The optional D retains denominators and previously checked pivot opens. -/
theorem d1_common_cluster_minors
    {K L A G : Type*} [Field K] [Infinite K] [Fintype L] [Fintype G]
    {I E : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (labels : ∀ g, I g ⊕ (I g ⊕ E g) ≃ L) (cols : ∀ g, (I g ⊕ I g) ↪ A)
    (u w : L → K) (hu : Function.Injective u)
    (hw : ∀ g (j : I g), w (labels g (.inr (.inl j))) ≠ 0)
    (D : MvPolynomial ((L × A) ⊕ L) K) (hD : D ≠ 0) :
    ∃ x : (L × A) ⊕ L → K, MvPolynomial.eval x D ≠ 0 ∧
      ∀ g, ((d1ClusterPolynomial (fun i => labels g (.inl i)) (cols g)
        (fun i h => w h / (u h-u (labels g (.inl i))))).map
          (MvPolynomial.eval x)).det ≠ 0 := by
  classical
  let Q (g : G) : MvPolynomial ((L × A) ⊕ L) K :=
    (d1ClusterPolynomial (fun i => labels g (.inl i)) (cols g)
      (fun i h => w h/(u h-u (labels g (.inl i))))).det
  have hQ (g : G) : Q g ≠ 0 := d1Cluster_det_ne_zero (labels g) (cols g) u w hu (hw g)
  have hprod : D*(∏ g,Q g) ≠ 0 :=
    mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  have hex : ∃ x : (L × A) ⊕ L → K, MvPolynomial.eval x (D*(∏ g,Q g)) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun x => by rw [h, map_zero])
  obtain ⟨x,hx⟩ := hex
  rw [map_mul,map_prod] at hx
  obtain ⟨hxD,hxQ⟩ := mul_ne_zero_iff.mp hx
  refine ⟨x,hxD,fun g => ?_⟩
  have hh := Finset.prod_ne_zero_iff.mp hxQ g (Finset.mem_univ g)
  dsimp only [Q] at hh
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hh
  exact hh

#print axioms d1_common_cluster_minors
end RectangularH3.FirstAxes.SixOne
