import NearScan134

/-! A necessary upper-axis bound for the pure NEAR12 gate.  Its
failure is only a failure of this construction, not of H3. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Reserving three spare owners in every row gives a global cap.
This does not depend on the offset or any other routing condition. -/
theorem rank_cap_of_reserve150 {a b c : ℕ} (ha : 0<a)
    (reserve : ∀ i, 2*degree a b c i+3≤owners a b c i) :
    3*rank a b c+3*a≤2*(a*b) := by
  have ht : ∑ i, owners a b c i = rank a b c :=
    balanced_owner_total100 (R:=rank a b c) ha
  have hrot :
      ∑ i, owners a b c (finRotate a i) = rank a b c :=
    (Equiv.sum_comp (finRotate a) (owners a b c)).trans ht
  have hd' (i : Fin a) :
      owners a b c i + owners a b c (finRotate a i) ≤ degree a b c i+b := by
    change _ ≤ (owners a b c i+owners a b c (finRotate a i)-b)+b
    omega
  have hd : rank a b c + rank a b c ≤ (∑ i, degree a b c i) + a*b := by
    simpa only [Finset.sum_add_distrib, ht, hrot, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hd' i)
  have hr : 2*(∑ i, degree a b c i)+3*a≤rank a b c := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm a 3] using
      (Finset.sum_le_sum (s:=Finset.univ) fun i _ => reserve i)
  omega

/-- In every row-4 format the literal pure gate stops strictly short
of the upper seam, even before checking its width or cyclic tests. -/
theorem third_cap_of_pure_gate150 {a b c : ℕ} (ha : 13≤a) (off : Fin a)
    (h : PureGate a b c off) : c+10≤2*(a+b-2) := by
  let L := a+b-2
  let R := rank a b c
  have ha0 : 0<a := by omega
  have hD : 0<L+c := by dsimp [L]; omega
  have hD' : a+b+c-2=L+c := by dsimp [L]; omega
  have hR : a*b*c≤(L+c)*R := by
    change a*b*c≤(L+c)*expected a b c
    unfold expected
    rw [hD']
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have h1 := Nat.mul_le_mul_left (L+c) (rank_cap_of_reserve150 ha0 h.reserve)
  have h2 := Nat.mul_le_mul_left 3 hR
  change (L+c)*(3*R+3*a) ≤ (L+c)*(2*(a*b)) at h1
  have hend : (b+3)*c+3*L≤2*b*L := by
    have hprod : a*((b+3)*c+3*L)≤a*(2*b*L) := by nlinarith only [h1,h2]
    exact Nat.le_of_mul_le_mul_left hprod ha0
  change c+10≤2*L
  by_contra! hn
  have hsmall : 2*L≤c+9 := by omega
  have hmul := Nat.mul_le_mul_left (b+3) hsmall
  have hL : 9*(b+3)<9*L := by dsimp [L]; omega
  nlinarith only [hend,hmul,hL]

theorem selectPure_none_of_upper150 {n b c : ℕ} (ha : 13≤n+1)
    (hc : 2*((n+1)+b-2) < c+10) :
    selectPure (n:=n) b c = none := by
  rw [selectPure_none]
  rintro ⟨off,hgate⟩
  exact (not_lt_of_ge (third_cap_of_pure_gate150 ha off hgate)) hc

#print axioms rank_cap_of_reserve150
#print axioms third_cap_of_pure_gate150
#print axioms selectPure_none_of_upper150
end RectangularH3.SmallWide.Near134
