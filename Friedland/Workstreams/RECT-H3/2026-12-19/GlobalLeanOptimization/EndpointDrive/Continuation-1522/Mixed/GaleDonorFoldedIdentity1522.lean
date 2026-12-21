import GaleDonorElimination1522

namespace RectangularH3.Gale
open Matrix
open scoped BigOperators
noncomputable section
variable {D T E G Q : Type*} [Fintype G] [Fintype Q]

theorem donor_packed_weight_fold1522 (L : D → D ⊕ T → ℤ)
    (H : D ⊕ T → Matrix E G GaleF1422) (π : D → G → E) (η : D → Q → E)
    (U : D × Q → GaleF1422) (V : D → G → GaleF1422)
    (hV : ∀ d g, V d g = -(∑ q, U (d,q) * H (.inl d) (η d q) g))
    (d : D) (t : T) (k : G) :
    (∑ q, U (d,q) * donorReduced1522 L H π η (d,q) (t,k)) =
    ∑ i : Q ⊕ G,
      ((L d (.inr t) : GaleF1422) * Sum.elim (fun q => U (d,q)) (V d) i) *
        H (.inr t) (Sum.elim (η d) (π d) i) k := by
  simp only [Fintype.sum_sum_type, donorReduced1522, Sum.elim_inl, Sum.elim_inr,
    hV, mul_sub, Finset.sum_sub_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  congr 1
  · apply Finset.sum_congr rfl
    intro q _
    ac_rfl
  · congr 1
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro g _
    ac_rfl

#print axioms donor_packed_weight_fold1522
end
end RectangularH3.Gale
