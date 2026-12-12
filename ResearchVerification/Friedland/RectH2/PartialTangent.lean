import ResearchVerification.Friedland.RectH2.ExactTarget

/-! Actual partial tangent of the original proof: all q radial third
arms and the first two arms of precisely the p full owners. There are
no independently assignable entries of a projected normal matrix. -/
namespace ResearchVerification.Friedland.RectH2.PartialTangent

open scoped BigOperators
open MvPolynomial

variable {I J K R : Type}

def leftOwner {S : Type} : R ⊕ S → Bool
  | .inl _ => true
  | .inr _ => false

def rightOwner {S : Type} : R ⊕ S → Bool
  | .inl _ => false
  | .inr _ => true

abbrev Col (I J K R : Type) := R × (I ⊕ (J ⊕ K))

def pack {S : Type} (x : R → I → S) (y : R → J → S)
    (z : R → K → S) : Col I J K R → S :=
  fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))

/-- The genuine partial Segre columns, over any coefficient ring.
Nonowned first/second arms are zero, and every third arm is kept. -/
def matrix {S : Type} [CommRing S] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (own : R → Bool)
    (x : R → I → S) (y : R → J → S) (z : R → K → S) :
    Matrix (I × J × K) (Col I J K R) S :=
  fun (i,j,k) (t,d) => match d with
    | .inl i' => if own t = true ∧ i'=i then y t j*z t k else 0
    | .inr (.inl j') => if own t = true ∧ j'=j then x t i*z t k else 0
    | .inr (.inr k') => if k'=k then x t i*y t j else 0

def At [Fintype R] (own : R → Bool)
    (x : R → I → ℂ) (y : R → J → ℂ) (z : R → K → ℂ) : Prop :=
  ∀ T : I → J → K → ℂ,
    ∃ u : R → I → ℂ, ∃ v : R → J → ℂ, ∃ w : R → K → ℂ,
      ∀ i j k, T i j k = ∑ t,
        ((if own t = true then u t i*(y t j*z t k)+
          x t i*(v t j*z t k) else 0)+x t i*(y t j*w t k))

def Spans [Fintype R] (own : R → Bool) : Prop :=
  ∃ x : R → I → ℂ, ∃ y : R → J → ℂ, ∃ z : R → K → ℂ, At own x y z

/-- Reindex the owner labels without changing the actual factor tuple
or its span. -/
theorem reindex_labels {R' : Type} [Fintype R] [Fintype R']
    (e : R' ≃ R) (own : R → Bool) (h : Spans (I:=I) (J:=J) (K:=K) own) :
    Spans (I:=I) (J:=J) (K:=K) (own ∘ e) := by
  obtain ⟨x,y,z,hs⟩ := h
  refine ⟨x ∘ e,y ∘ e,z ∘ e,?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := hs T
  refine ⟨u ∘ e,v ∘ e,w ∘ e,?_⟩
  intro i j k
  exact (ht i j k).trans (e.sum_comp (fun t =>
    ((if own t = true then u t i*(y t j*z t k)+
      x t i*(v t j*z t k) else 0)+x t i*(y t j*w t k)))).symm

section Matrix

variable [Fintype I] [Fintype J] [Fintype K] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem action (own : R → Bool)
    (x : R → I → ℂ) (y : R → J → ℂ) (z : R → K → ℂ)
    (g : Col I J K R → ℂ) (i : I) (j : J) (k : K) :
    (matrix own x y z).mulVec g (i,j,k) = ∑ t,
      ((if own t = true then g (t,.inl i)*(y t j*z t k)+
        x t i*(g (t,.inr (.inl j))*z t k) else 0)+
        x t i*(y t j*g (t,.inr (.inr k)))) := by
  change (∑ s : Col I J K R, matrix own x y z (i,j,k) s*g s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  by_cases h : own t = true
  · simp [matrix,h,ite_mul,Finset.sum_ite_eq']
    ring
  · simp [matrix,h,ite_mul,Finset.sum_ite_eq']
    ring

theorem at_iff_surjective (own : R → Bool)
    (x : R → I → ℂ) (y : R → J → ℂ) (z : R → K → ℂ) :
    At own x y z ↔ Function.Surjective (matrix own x y z).mulVec := by
  constructor
  · intro h T
    obtain ⟨u,v,w,ht⟩ := h (fun i j k => T (i,j,k))
    refine ⟨pack u v w,?_⟩
    funext q
    obtain ⟨i,j,k⟩ := q
    rw [action]
    exact (ht i j k).symm
  · intro h T
    obtain ⟨g,hg⟩ := h (fun q => T q.1 q.2.1 q.2.2)
    refine ⟨fun t i => g (t,.inl i),fun t j => g (t,.inr (.inl j)),
      fun t k => g (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hg (i,j,k)).symm.trans (action own x y z g i j k)

end Matrix

section Evaluation
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Specialization commutes with all genuine tangent entries. -/
theorem eval_matrix {V : Type} (own : R → Bool)
    (x : R → I → MvPolynomial V ℂ) (y : R → J → MvPolynomial V ℂ)
    (z : R → K → MvPolynomial V ℂ) (p : V → ℂ) :
    (matrix own x y z).map (eval p) =
      matrix own (fun t i => eval p (x t i)) (fun t j => eval p (y t j))
        (fun t k => eval p (z t k)) := by
  ext q d
  rcases q with ⟨i,j,k⟩
  rcases d with ⟨t,i'|j'|k'⟩ <;>
    simp only [Matrix.map_apply,matrix] <;> split <;> simp

end Evaluation

/-- The paper uses p owned and q-p unowned labels. The sum index type
makes the distinction explicit; p ≤ q is supplied by each budget theorem. -/
def Witness (b T q p : ℕ) : Prop :=
  Spans (I:=Fin 3) (J:=Fin b) (K:=Fin T)
    (leftOwner (R:=Fin p) (S:=Fin (q-p)))

#print axioms reindex_labels
#print axioms action
#print axioms at_iff_surjective
#print axioms eval_matrix
end ResearchVerification.Friedland.RectH2.PartialTangent
