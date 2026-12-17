import ThirdPointwiseCyclicInputs103

namespace RectangularH3.ThirdGap.Pointwise
open scoped BigOperators

structure NumericTransportInputs (u : Cert) where
  cls : ∀ j : Fin 2,
    Fin (senderIndices u (classWeight j)).length ≃ {i : Fin u.a // ownerClass u i=j}
  ha : 8≤u.a
  hab : u.a≤u.b
  admissible : c u < (u.a-1)*(u.b-1)
  rankEnough : c u≤R u
  ownerTotal : (∑ i,owners u i)=R u
  ownerPositive : ∀ i, 0 < owners u i
  ownerWidth : ∀ i, owners u i<u.b
  fullPivot : ∀ g, u.b ≤ owners u g+owners u ((finRotate u.a).symm g)
  slotsPositive : ∀ g : Fin u.a, 0<e u g.val
  slotWidth : ∀ (j : Fin 2) (g : Fin u.a), 2*classWeight j+1 ≤ e u g.val
  weight : ∀ i, classWeight (ownerClass u i)=owners u i-(u.b-owners u (finRotate u.a i))
  quota : ∀ j : Fin 2,
    let w := classWeight j
    let n := (senderIndices u w).length
    let S (i : Fin n) := owners u ((cls j i).val)
    let Q (g : Fin u.a) := receiverQ u w g.val
    let sm := (senders u w).foldl max 0
    let qm := (targets u w).foldl max 0
    4≤n ∧ n≤u.a ∧ (∀ i, S i≤sm) ∧ (∀ g, Q g≤qm) ∧
    (∑ i, S i)=(∑ g, Q g) ∧
    (∀ i, ((u.a-1)/n+2)*(2*w+1)≤S i) ∧
    (∀ g, 2*(2*w+1)≤Q g) ∧
    (u.a+n-1)*(2*w+1)+(sm+2*qm)≤(∑ g, Q g) ∧
    (u.a+n-1)*(2*w+1)+(2*sm+qm)≤(∑ g, Q g)
  slotCap : ∀ g : Fin u.a,
    (∑ j : Fin 2, (classWeight j+1)*ceil (receiverQ u (classWeight j) g.val) (e u g.val))
      ≤ K u g.val
  derivative : ∀ g : Fin u.a,
    X u g.val ≤ ∑ j : Fin 2, classWeight j*receiverQ u (classWeight j) g.val

/-- Every verified mask gives the original finite class enumerations and
all simultaneous numeric (1)/(2) inputs. Pure tangent geometry is separate. -/
noncomputable def numeric_transport_of_check103 {u : Cert} (checked : check u = true) :
    NumericTransportInputs u := by
  let h := check_sound checked
  have ha : 9≤u.a := h.1.1
  have loc := fun i => exact_cyclic_row103 h i
  refine {
    cls := finiteClassEnumeration u h
    ha := by omega
    hab := h.1.2.1
    admissible := h.1.2.2.1
    rankEnough := h.1.2.2.2.1
    ownerTotal := exact_owner_total103 h
    ownerPositive := fun i => (loc i).1
    ownerWidth := fun i => (loc i).2.1
    fullPivot := fun i => (loc i).2.2.1
    slotsPositive := fun i => ?_
    slotWidth := fun j i => ?_
    weight := fun i => (loc i).2.2.2.2
    quota := fun j => ?_
    slotCap := fun g => ?_
    derivative := fun g => ?_
  }
  · have hh := (checked_row h i.isLt).2.2.1
    omega
  · have hh := (checked_row h i.isLt).2.2.1
    rcases classWeight_options j with hw|hw <;> omega
  · simpa only [owners,finiteClassEnumeration_marks] using
      (checked_hall_class103 h (classWeight j) (classWeight_options j))
  · rw [Fin.sum_univ_two]
    exact (exact_quotas103 h g).2
  · rw [Fin.sum_univ_two,show classWeight 0=1 from rfl,show classWeight 1=2 from rfl,one_mul]
    exact (exact_quotas103 h g).1

#print axioms numeric_transport_of_check103
end RectangularH3.ThirdGap.Pointwise
