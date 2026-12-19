import CoreFanReserveBasis192

/-! CORE_FANS §3 literal product lifts. The common-choice argument for
the private slots is separate; this file verifies the exact radial
identities once slots and scalar prescriptions have been chosen. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

variable {K U Q : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup Q] [Module K Q]

/-- On a spare row, prescribing F_j(v_i)=lambda F_i(v_i) makes the
actual product difference (e_j-lambda e_i) tensor v_i radial.
No artificial independent cotangent variables occur. -/
theorem coreFan_spare_radial192 (Fj Fi : U →ₗ[K] Q) (lam : K) (v : U)
    (hv : Fj v=lam • Fi v) :
    (Fj-lam • Fi) v=0 := by
  change Fj v - lam • Fi v=0
  rw [hv,sub_self]

/-- For a scalar nonmark with owner e_j+x₀, the rank-one kernel lift
has second factor y - ∑v_i. The source scalar value is the *single*
scalar map value prescribed on that basis vector. Its cancelled
core value is evaluated at the very same private slots. -/
theorem coreFan_scalar_radial192 {h : ℕ} (Fj Fx : U →ₗ[K] Q)
    (Fi : Fin h → U →ₗ[K] Q) (lam : K) (v : Fin h → U)
    (slot : ∀ i, Fj (v i)=lam • Fi i (v i))
    (scalarValue : Q)
    (prescribed : scalarValue = ∑ i, (Fx+lam • Fi i) (v i)) :
    scalarValue + (Fj+Fx) (-∑ i,v i) = 0 := by
  have hl (i : Fin h) : (Fj+Fx) (v i)=(Fx+lam • Fi i) (v i) := by
    change Fj (v i)+Fx (v i)=Fx (v i)+lam • Fi i (v i)
    rw [slot i,add_comm]
  rw [map_neg, map_sum]
  have hsum : (∑ i, (Fj+Fx) (v i))=∑ i, (Fx+lam • Fi i) (v i) :=
    Finset.sum_congr rfl (fun i _ => hl i)
  rw [prescribed,hsum,add_neg_cancel]

/-- Coupled scalar and core data for all nonmark cells. Choosing
independent slots and one common quotient is the preceding open
condition; the resulting scalar map is not chosen separately for
each cell. Its marked columns remain exactly zero. -/
theorem coreFan_scalar_record192 {p s k T h : ℕ} (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (hT : k≤T) (spare : Fin s → U →ₗ[K] Q)
    (base : ReserveNonmark192 mark s → U →ₗ[K] Q)
    (Fi : Fin h → U →ₗ[K] Q) (lam : K)
    (v : ReserveNonmark192 mark s → Fin h → U)
    (slot : ∀ q i, spare (reserveAddress192 hT extra q).1 (v q i)=lam • Fi i (v q i)) :
    ∃ L : ScalarCoeffs192 K p s k →ₗ[K] Q,
      (∀ j l, L (Pi.single (.inr j,l) 1) +
        (spare (reserveAddress192 hT extra (.inl (j,l))).1+base (.inl (j,l))) (-∑ i,v (.inl (j,l)) i)=0) ∧
      (∀ x : ReserveCell192 mark,
        L (Pi.single (baseCell192 mark x) 1+Pi.single (addedCell192 mark extra x) 1) +
        (spare (reserveAddress192 hT extra (.inr x)).1+base (.inr x)) (-∑ i,v (.inr x) i)=0) ∧
      ∀ l, L (Pi.single (.inl (mark l),l) 1)=0 := by
  let val (q : ReserveNonmark192 mark s) : Q := ∑ i, (base q+lam • Fi i) (v q i)
  obtain ⟨L,hSpare,hBase,hMark⟩ := scalarReservePrescription192 K mark extra val
  refine ⟨L,?_,?_,hMark⟩
  · intro j l
    exact coreFan_scalar_radial192 _ _ Fi lam (v (.inl (j,l))) (slot (.inl (j,l))) _ (hSpare j l)
  · intro x
    exact coreFan_scalar_radial192 _ _ Fi lam (v (.inr x)) (slot (.inr x)) _ (hBase x)

#print axioms coreFan_spare_radial192
#print axioms coreFan_scalar_radial192
#print axioms coreFan_scalar_record192
end RectangularH3.FortyEight.SmallWide
