import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.Tactic.Abel

/-! Literal first-two-row piece of WIDTHFREE_SECOND §2.
No contact scalar bound or joint marked dominance is inferred here. -/
namespace RectangularH3.SecondCore87
variable {K Y D : Type*} [Field K]
variable [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

/-- F₁=(I,0), F₂=(A,P), in the actual direct-sum chart. -/
def pairCore (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) : Y × Y →ₗ[K] Y × D :=
  ((LinearMap.fst K Y Y) + A.comp (LinearMap.snd K Y Y)).prod
    (P.comp (LinearMap.snd K Y Y))

theorem pairCore_formula (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (u v : Y) :
    pairCore A P (u,v) = (u+A v,P v) := rfl

/-- Each actual coordinate arrow (−v,v) is one pair-product owner,
not a separate velocity chosen after taking a quotient. -/
def radial (P : Y →ₗ[K] D) (v : LinearMap.ker P) : Y × Y :=
  (- (v : Y),(v : Y))

theorem radial_exhausts (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D)
    (agree : ∀ v : Y, P v = 0 → A v = v) (u v : Y) :
    pairCore A P (u,v)=0 ↔ ∃ w : LinearMap.ker P, radial P w = (u,v) := by
  rw [pairCore_formula]
  constructor
  · intro h
    have hp : P v = 0 := congrArg Prod.snd h
    have hu : u+A v=0 := congrArg Prod.fst h
    refine ⟨⟨v,hp⟩,?_⟩
    rw [agree v hp] at hu
    exact Prod.ext (eq_neg_of_add_eq_zero_left hu).symm rfl
  · rintro ⟨w,hw⟩
    have hs : (w:Y)=v := congrArg Prod.snd hw
    have hf : -(w:Y)=u := congrArg Prod.fst hw
    have hp : P v = 0 := hs ▸ w.property
    have hsum : u + A v = 0 := by rw [agree v hp, ← hs, ← hf, neg_add_cancel]
    exact Prod.ext hsum hp

theorem radial_injective (P : Y →ₗ[K] D) : Function.Injective (radial P) := by
  intro v w h
  exact Subtype.ext (congrArg Prod.snd h)

/-- The first two row images jointly cover V₀⊕D₀ when P is onto. -/
theorem pairCore_onto (A : Y →ₗ[K] Y) (P : Y →ₗ[K] D)
    (hP : Function.Surjective P) : Function.Surjective (pairCore A P) := by
  rintro ⟨x,z⟩
  obtain ⟨v,hv⟩ := hP z
  refine ⟨(x-A v,v),?_⟩
  rw [pairCore_formula,sub_add_cancel,hv]


/-- Three actual core rows, where the last two use the same P. -/
def tripleCore (A C : Y →ₗ[K] Y) (P : Y →ₗ[K] D) (u : Y × Y × Y) : Y × D :=
  (u.1 + A u.2.1 + C u.2.2, P u.2.1 + P u.2.2)

/-- At an eigenvector of C-A, the coefficients (-lam,-1,1) give one
literal rank-one radial killed by the common quotient. -/
theorem eigen_radial (A C : Y →ₗ[K] Y) (P : Y →ₗ[K] D)
    (lam : K) (w : Y) (h : C w - A w = lam • w) :
    tripleCore A C P (-(lam • w),-w,w) = 0 := by
  change (-(lam • w) + A (-w) + C w, P (-w) + P w) = (0,0)
  rw [map_neg,map_neg,show C w = lam • w + A w from (sub_eq_iff_eq_add).mp h]
  exact Prod.ext (by abel) (neg_add_cancel _)

#print axioms radial_exhausts
#print axioms pairCore_onto
#print axioms eigen_radial
end RectangularH3.SecondCore87

