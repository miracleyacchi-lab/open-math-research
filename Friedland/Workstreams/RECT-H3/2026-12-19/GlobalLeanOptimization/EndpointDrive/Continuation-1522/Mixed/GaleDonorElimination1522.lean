import GaleCoordinateComplement1458

namespace RectangularH3.Gale
open Matrix
open scoped BigOperators
noncomputable section

variable {D T E G Q : Type*} [Fintype D] [Fintype T] [Fintype G]
  [DecidableEq D] [DecidableEq G]

def donorReduced1522 (L : D → D ⊕ T → ℤ)
    (H : D ⊕ T → Matrix E G GaleF1422)
    (π : D → G → E) (η : D → Q → E) :
    Matrix (D × Q) (T × G) GaleF1422 :=
  fun (d,q) (t,k) => (L d (.inr t) : GaleF1422) *
    (H (.inr t) (η d q) k - ∑ g, H (.inl d) (η d q) g * H (.inr t) (π d g) k)

theorem galeReduced_inj_of_donorReduced1522
    (L : D → D ⊕ T → ℤ) (H : D ⊕ T → Matrix E G GaleF1422)
    (π : D → G → E) (η : D → Q → E)
    (hL : ∀ d e, L d (.inl e) = if e = d then 1 else 0)
    (hπ : ∀ d g k, H (.inl d) (π d g) k = if k = g then 1 else 0)
    (hRed : Function.Injective (donorReduced1522 L H π η).mulVec) :
    Function.Injective (galeReduced1422 L H).mulVec := by
  intro u v hu
  let z := u-v
  have hz : (galeReduced1422 L H).mulVec z = 0 := by
    change (galeReduced1422 L H).mulVec (u-v) = 0
    rw [Matrix.mulVec_sub,hu,sub_self]
  let ord (d : D) (e : E) :=
    ∑ t : T, (L d (.inr t) : GaleF1422) * ∑ k : G, H (.inr t) e k * z (.inr t,k)
  have he (d : D) (e : E) :
      (∑ g, H (.inl d) e g * z (.inl d,g)) + ord d e = 0 := by
    have hh := congrFun hz (d,e)
    simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,
      galeReduced1422,hL,ord,Finset.mul_sum,mul_assoc,ite_mul] using hh
  have hd (d : D) (g : G) : z (.inl d,g) = -ord d (π d g) := by
    have hh := he d (π d g)
    simp [hπ,ite_mul] at hh
    exact eq_neg_of_add_eq_zero_left hh
  let w : T × G → GaleF1422 := fun (t,k) => z (.inr t,k)
  have hw (d : D) (q : Q) :
      (donorReduced1522 L H π η).mulVec w (d,q) =
        ord d (η d q) - ∑ g, H (.inl d) (η d q) g * ord d (π d g) := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,donorReduced1522,w,
      mul_sub,sub_mul,Finset.sum_sub_distrib,ord,Finset.mul_sum]
    congr 1
    · simp only [mul_assoc]
    · simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro g _
      ac_rfl
  have hw0 : (donorReduced1522 L H π η).mulVec w = 0 := by
    funext ⟨d,q⟩
    rw [hw]
    have hh := he d (η d q)
    simp only [hd,mul_neg,Finset.sum_neg_distrib] at hh
    change _ = (0 : GaleF1422)
    rw [sub_eq_add_neg, add_comm]
    exact hh
  have ww : w = 0 := hRed (hw0.trans (Matrix.mulVec_zero _).symm)
  have hOrd (d : D) (e : E) : ord d e = 0 := by
    have h (t : T) (k : G) : z (.inr t,k) = 0 := congrFun ww (t,k)
    simp [ord,h]
  apply sub_eq_zero.mp
  change z = 0
  funext ⟨t,k⟩
  cases t with
  | inl d => simp [hd,hOrd]
  | inr t => exact congrFun ww (t,k)

#print axioms galeReduced_inj_of_donorReduced1522
end
end RectangularH3.Gale
