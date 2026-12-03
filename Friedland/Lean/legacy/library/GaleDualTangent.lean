import Mathlib

/-! Research candidate, not yet elaborated by Lean. The exact sequence hypotheses
are ordinary assumptions, not axioms; they must be discharged using a basis of
ker G. This is only the abstract duality bridge, not the original conjecture. -/
namespace FriedlandResearch.GaleDual

open scoped BigOperators

variable {K P C D E : Type*} [Field K]
  [Fintype P] [Fintype C]

def evaluate (Z : Matrix P C K) (H : D → C → K) (t : P) (i : D) : K :=
  Z.mulVec (H i) t

/-- Evaluation at the third factors identifies annihilator tensors with
families of vectors in the local annihilators satisfying Gale relations. -/
theorem detect_iff
    (Z : Matrix P C K) (G : Matrix E P K)
    (N : P → Set (D → K))
    (hinj : Function.Injective Z.mulVec)
    (hexact : ∀ v : P → K, G.mulVec v = 0 ↔ ∃ u : C → K, Z.mulVec u = v) :
    (∀ H : D → C → K, (∀ t, evaluate Z H t ∈ N t) → H = 0) ↔
    (∀ v : P → D → K, (∀ t, v t ∈ N t) →
      (∀ i : D, G.mulVec (fun t => v t i) = 0) → v = 0) := by
  classical
  constructor
  · intro primal v hv hg
    choose H hH using fun i : D => (hexact (fun t => v t i)).mp (hg i)
    have he : evaluate Z H = v := by
      funext t i
      exact congrFun (hH i) t
    have hzero : H = 0 := primal H (by rw [he]; exact hv)
    rw [← he, hzero]
    funext t i
    simp [evaluate, Matrix.mulVec, dotProduct]
  · intro dual H hH
    have hg (i : D) : G.mulVec (fun t => evaluate Z H t i) = 0 :=
      (hexact _).mpr ⟨H i, rfl⟩
    have hz := dual (evaluate Z H) hH hg
    funext i
    apply hinj
    funext t
    have ht := congrFun (congrFun hz t) i
    simpa [evaluate, Matrix.mulVec, dotProduct] using ht

/-- Integer arithmetic form of the exact equality of the primal and dual slack. -/
theorem slack (a b c r : ℤ) :
    (a*b-r)*(r-c)-r*((a*b-r)-(a+b-2)) =
      r*(a+b+c-2)-a*b*c := by ring

end FriedlandResearch.GaleDual
