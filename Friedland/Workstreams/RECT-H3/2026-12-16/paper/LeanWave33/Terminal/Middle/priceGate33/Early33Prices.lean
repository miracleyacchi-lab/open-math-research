import WidePrices33
import Early32PlateauCore

/-!
# Genuine price tests in both orientations

The cost construction only uses an ordered triple to derive its initial
label inequalities. Preserve those inequalities explicitly and use the
same actual block and completion lemmas after interchanging a and b.
This is not a permutation of a Strict hypothesis.
-/
namespace RectangularH3.Middle33
open Wide29 Split26 SubmissionWave32

/-- The label count need not be critical. The axes need not be sorted. -/
theorem paid_grid {a b c R t : ℕ} (ha : 2≤a) (hc : c<R) (hr : R≤(a-1)*b)
    (P : Paid a c R t ((a-1)*b-R)) (h : t≤b) : GridSpan a b c R := by
  have Q : Paid a c R (b-t) 0 :=
    Paid.single hc (by omega) (by rw [zero_price a hc];omega)
  have S := P.add Q
  rw [Nat.add_sub_of_le h,Nat.add_zero] at S
  have J := S.2 R (Nat.add_sub_of_le hr) le_rfl
  exact grid_of_realized (J.close le_rfl)

def Tariff (a b c R : ℕ) : Prop :=
  let m := a-2
  let n := (a-1)*b-R
  3≤a ∧ c<R ∧ R≤(a-1)*b ∧
    price a c R m * (n/m) + price a c R (n%m) ≤ b

instance (a b c R : ℕ) : Decidable (Tariff a b c R) := by
  unfold Tariff
  infer_instance

theorem tariff_grid {a b c R : ℕ} (h : Tariff a b c R) : GridSpan a b c R := by
  obtain ⟨ha,hc,hr,hw⟩ := h
  let m := a-2
  let n := (a-1)*b-R
  have hm := Nat.mod_lt n (by unfold m;omega : 0<m)
  have P : Paid a c R (price a c R m*(n/m)+price a c R (n%m)) (m*(n/m)+n%m) :=
    ((Paid.single hc (by unfold m;omega : m+2≤a) le_rfl).repeat (n/m)).add
      (Paid.single hc (by unfold m at *;omega : n%m+2≤a) le_rfl)
  rw [Nat.div_add_mod] at P
  exact paid_grid (by omega) hc hr P hw

def Bidirectional (a b c : ℕ) : Prop :=
  Tariff a b c (expected a b c) ∨ Tariff b a c (expected a b c)

instance (a b c : ℕ) : Decidable (Bidirectional a b c) := by
  unfold Bidirectional
  infer_instance

theorem bidirectional_grid {a b c : ℕ} (h : Bidirectional a b c) :
    GridSpan a b c (expected a b c) :=
  h.elim tariff_grid (fun h' => Boundary.Matching.swap_first (tariff_grid h'))

theorem price_mono {a c t R : ℕ} (hct : c≤t) (ht : t<R) (u : ℕ) :
    price a c R u ≤ price a t R u := by
  apply (price_le (hct.trans_lt ht)).mpr
  have h := (price_le (a:=a) (u:=u) ht).mp (le_refl (price a t R u))
  exact (Nat.mul_le_mul_left u (Nat.add_le_add_right hct u)).trans
    (h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le_sub_left hct R) _)))

theorem tariff_down {a b c t R : ℕ} (hct : c≤t) (h : Tariff a b t R) :
    Tariff a b c R := by
  obtain ⟨ha,ht,hr,hw⟩ := h
  exact ⟨ha,hct.trans_lt ht,hr,(Nat.add_le_add
    (Nat.mul_le_mul_right _ (price_mono hct ht _)) (price_mono hct ht _)).trans hw⟩

theorem lift_bidirectional {a b c : ℕ} :
    Lift Bidirectional a b c ↔ Bidirectional a b c := by
  constructor
  · rintro ⟨t,ht,he,h⟩
    unfold Bidirectional
    rw [he]
    exact h.imp (tariff_down ht) (tariff_down ht)
  · exact fun h => ⟨c,le_rfl,rfl,h⟩

/-- A strictly admissible example where the first orientation fails. -/
theorem swapped_example :
    ¬ Tariff 14 15 114 (expected 14 15 114) ∧
      Bidirectional 14 15 114 ∧ GridSpan 14 15 114 170 := by
  have h : Bidirectional 14 15 114 := by decide +kernel
  exact ⟨by decide +kernel,h,bidirectional_grid h⟩

#print axioms tariff_grid
#print axioms lift_bidirectional
#print axioms swapped_example
end RectangularH3.Middle33
