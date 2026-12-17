import SecondReserveFamily91

/-! Exact count and retained diagonal equations for the constructed family. -/
namespace RectangularH3.SecondReserve90
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

abbrev TruncIdx91 (I J R : Finset K) :=
  (Unit ⊕ (↥I × ↥J)) ⊕ ↥((I ∪ J) \ R)

omit [Field K] in
theorem trunc_count91 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J) :
    Fintype.card (TruncIdx91 I J R) = (I.card+1)*(J.card+1)-R.card := by
  have h := Finset.card_le_card hR
  have hu := Finset.card_union_of_disjoint hIJ
  have he := (Nat.add_mul I.card 1 (J.card+1))
  have he' := Nat.mul_add I.card J.card 1
  simp only [TruncIdx91,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,
    Fintype.card_coe,Finset.card_sdiff_of_subset hR,hu,he,he',Nat.mul_one,Nat.one_mul]
  omega

theorem trunc_retained91 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J)
    (r : K) (hr : r∉I ∪ J) (p : TruncIdx91 I J R) (t : K) (ht : t∈R) :
    Sum.elim (oldRows91 I J) (fun u : ↥((I ∪ J) \ R) => addedRow91 I J r u) p (t,t) = 0 := by
  cases p with
  | inl p => exact old_rows_diagonal91 I J p t (hR ht)
  | inr u =>
    have hu := Finset.mem_sdiff.mp u.property
    exact extra_solves_retained91 I J R hIJ hR r u t hr hu.1 hu.2 ht

#print axioms trunc_count91
#print axioms trunc_retained91
end RectangularH3.SecondReserve90
