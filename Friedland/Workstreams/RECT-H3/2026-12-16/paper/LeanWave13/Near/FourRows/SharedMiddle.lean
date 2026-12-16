import MarkReindex

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {T P : Type*} [Fintype T] [Fintype P]

def sharedY (v : SharedVar P → ℂ) (j p : P) : ℂ := v (.inl (j,p))

def sharedRel (v : SharedVar P → ℂ) (j : Option P) (p : P) : ℂ :=
  j.elim (-(∑ k, sharedY v k p)) (fun k => sharedY v k p)

def sharedV (v : SharedVar P → ℂ) (j : Option P) : ℂ := v (.inr j)

def sharedDot (y f : P → ℂ) : ℂ := ∑ p, y p * f p

theorem shared_relation (v : SharedVar P → ℂ) (p : P) :
    ∑ j, sharedRel v j p = 0 := by
  rw [Fintype.sum_option]
  simp [sharedRel]


#print axioms shared_relation
end
end RectangularH3.OneSided
