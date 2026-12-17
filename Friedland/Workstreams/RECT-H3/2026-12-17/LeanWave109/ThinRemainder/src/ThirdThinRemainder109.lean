import ThirdDisjoint107

/-! Reuse the existing actual matching geometry on a different owner count.
The canonical index need not be used as the uniform slice size. -/
namespace RectangularH3.EarlyTransport46
open scoped Nat

def nextGap109 (a b : ℕ) : ℕ := a+b+1
def thirdSurplus109 (a b : ℕ) : ℕ :=
  expected a b (nextGap109 a b)*(a+b+(nextGap109 a b)-2)-a*b*(nextGap109 a b)
def smallerOwners109 (a b : ℕ) : ℕ := expected a b (nextGap109 a b) / (nextGap109 a b)
def leftoverOwners109 (a b : ℕ) : ℕ := expected a b (nextGap109 a b) % (nextGap109 a b)

/-- Identity for the literal critical rank, using the exact rounding surplus. -/
theorem third_remainder_fits_iff109 {a b : ℕ} (ha : 4≤a) (_hab : a≤b) :
    a*b-expected a b (nextGap109 a b) ≤ smallerOwners109 a b*(a+b-2) ↔
      leftoverOwners109 a b*(a+b-2) ≤ thirdSurplus109 a b := by
  let c := nextGap109 a b
  let L := a+b-2
  let D := a+b+c-2
  let R := expected a b c
  let u := smallerOwners109 a b
  let v := leftoverOwners109 a b
  let σ := thirdSurplus109 a b
  have hdiv : v+c*u=R := Nat.mod_add_div _ _
  have hD : 0<D := by dsimp [D,c,nextGap109]; omega
  have hDl : D=L+c := by dsimp [D,L]; omega
  have hR : R≤a*b := by
    change (a*b*c) ⌈/⌉ D ≤ a*b
    apply (ceilDiv_le_iff_le_mul hD).mpr
    rw [Nat.mul_comm D (a*b)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hN : a*b*c≤D*R := (ceilDiv_le_iff_le_mul hD).mp (show (a*b*c) ⌈/⌉ D ≤ R from le_rfl)
  have hσ : σ+a*b*c=R*D := by
    change (R*D-a*b*c)+a*b*c=R*D
    exact Nat.sub_add_cancel (by rwa [Nat.mul_comm R D])
  have hbud : σ+(a*b-R)*c=R*L := by
    rw [hDl,Nat.mul_add] at hσ
    rw [Nat.sub_mul]
    have hRc := Nat.mul_le_mul_right c hR
    omega
  have heq : R*L = v*L + (u*L)*c := by
    rw [←hdiv,Nat.add_mul]
    ring
  change a*b-R≤u*L ↔ v*L≤σ
  have hc : 0<c := by dsimp [c,nextGap109]; omega
  constructor
  · intro hh
    have h := Nat.mul_le_mul_right c hh
    omega
  · intro hh
    apply Nat.le_of_mul_le_mul_right _ hc
    omega

/-- The previous actual matching theorem does not need *canonical* owners.
It also works with the largest uniform count fitting the rank, if this
count covers the budget according to the exact remainder test. -/
theorem third_gap_thin_remainder_grid109 {a b s : ℕ}
    (h : ThirdThin107 a b s)
    (hres : leftoverOwners109 a b*(a+b-2) ≤ thirdSurplus109 a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have ha : 4≤a := by have := h.1.1; omega
  have hab : a≤b := h.1.2.1
  have hu : smallerOwners109 a b < s := (Nat.div_lt_iff_lt_mul (by
    dsimp [nextGap109]; omega)).mpr (by
    rw [Nat.mul_comm]; exact h.2.2.2.1)
  have h2 := h.2.2.2.2.1
  exact third_gap_canonical_matching_grid104 ha hab (t:=smallerOwners109 a b)
    (by omega) (Nat.mul_div_le _ _) ((third_remainder_fits_iff109 ha hab).mpr hres)

theorem third_gap_thin_multiple_grid109 {a b s : ℕ}
    (h : ThirdThin107 a b s)
    (hm : a+b+1 ∣ expected a b (a+b+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  apply third_gap_thin_remainder_grid109 h
  unfold leftoverOwners109 nextGap109
  rw [Nat.dvd_iff_mod_eq_zero.mp hm,Nat.zero_mul]
  exact Nat.zero_le _

/-- The same verified geometry is available without a thin-layer wrapper
when an explicit lower constant owner count meets the two budget tests. -/
theorem third_gap_matching_less_owners109 {a b s u : ℕ}
    (h : ThirdThin107 a b s) (hu : (a+b+1)*u≤expected a b (a+b+1))
    (hE : a*b-expected a b (a+b+1)≤u*(a+b-2)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  have ha : 4≤a := by have := h.1.1; omega
  have hs := h.2.2.2.1
  have h2 := h.2.2.2.2.1
  have hst : u<s := Nat.lt_of_mul_lt_mul_left (hu.trans_lt hs)
  exact third_gap_canonical_matching_grid104 ha h.1.2.1 (by omega) hu hE

#print axioms third_remainder_fits_iff109
#print axioms third_gap_thin_remainder_grid109
#print axioms third_gap_thin_multiple_grid109
#print axioms third_gap_matching_less_owners109
end RectangularH3.EarlyTransport46
