import WideBlocks33
import WideContactCost32

/-! A reusable scalar test for arbitrary mixtures of true sparse charts.
No divisibility, full-rank seed, or gap assumption enters this test. -/
namespace RectangularH3.Wide29
open Split26 Packet.Multi.Spare
variable {a b c R t k u w v : ℕ}

/-- Composable charges, including repeated or zero entries. -/
theorem Paid.mixed (ha : 2≤a) (hc : c<R) (charges : List ℕ)
    (h : ∀ u ∈ charges, u+2≤a) :
    Paid a c R (charges.map (price a c R)).sum charges.sum := by
  induction charges with
  | nil =>
    have G := Paid.single hc (show 0+2≤a by omega) (zero_price a hc).le
    exact G
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (Paid.single hc (h u (by simp)) le_rfl).add
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem mixed_prices (H : Strict a b c) (charges : List ℕ)
    (hu : ∀ u ∈ charges, u+2≤a)
    (he : charges.sum=deficit a b c-b)
    (hw : (charges.map (price a c (expected a b c))).sum≤b) :
    SpanAt a b c := by
  have ha := H.first
  have P := Paid.mixed (by omega : 2≤a) (ceiling_bounds H).1 charges hu
  rw [he] at P
  exact P.complete H hw

theorem two_prices (H : Strict a b c) (hu : u+2≤a) (hv : v+2≤a)
    (he : u*k+v=deficit a b c-b)
    (hw : price a c (expected a b c) u*k+price a c (expected a b c) v≤b) :
    SpanAt a b c := by
  have hc := (ceiling_bounds H).1
  have P := ((Paid.single hc hu le_rfl).repeat k).add (Paid.single hc hv le_rfl)
  rw [he] at P
  exact P.complete H hw

/-- Canonical two-price criterion. The number of equal blocks and
the exceptional charge are both chosen by Euclidean division. -/
theorem canonical_prices (H : Strict a b c)
    (hw : let m := a-2
          let n := deficit a b c-b
          let p := price a c (expected a b c)
          p m*(n/m)+p (n%m)≤b) : SpanAt a b c := by
  have ha := H.first
  have hm := Nat.mod_lt (deficit a b c-b) (by omega : 0<a-2)
  exact two_prices H (by omega) (by omega) (Nat.div_add_mod _ _) hw

/-- Comparing exact charge with ambient slack allows a matrix residual
of arbitrary width. Only divisibility of the excess by a−2 is retained
in this corollary, not in the two-price theorem. -/
theorem full_charge (H : Strict a b c) (ht : 0<t)
    (he : deficit a b c=b+(a-2)*k) (hb : b=t*k+w)
    (hs : (a-2)*w*(a-2+c)≤t*slack32 a b c) : SpanAt a b c := by
  have ha := H.first
  have hc := (ceiling_bounds H).1
  let m := a-2
  let p := (a-1)*t-m
  have hp : p+m=(a-1)*t :=
    Nat.sub_add_cancel ((show m≤a-1 by unfold m;omega).trans (Nat.le_mul_of_pos_right _ ht))
  have hD := (matrix_affordable ht (by unfold m;omega) hp).2
  rw [Nat.mul_comm a t] at hD
  have hR : expected a b c+m*k=(a-1)*b := by
    have hy := (layer_owners H).2
    rwa [he,Nat.add_sub_cancel_left] at hy
  have hpay : t*expected a b c=p*b+m*w := by
    have A : t*expected a b c + t*(m*k) = p*b+m*w+t*(m*k) := by
      calc
        _ = t*((a-1)*b) := by rw [←Nat.mul_add,hR]
        _ = ((a-1)*t)*b := by ring
        _ = _ := by rw [←hp,hb]; ring
    exact Nat.add_right_cancel A
  have hpr : price a c (expected a b c) m≤t := by
    apply (price_iff hc hp).mpr
    have h := pay_remainder H hD hpay hs
    rwa [Nat.add_comm (t*expected a b c),Nat.mul_comm m p]
  have P := (Paid.single hc (show m+2≤a by unfold m;omega) hpr).repeat k
  apply Paid.complete H _ (show t*k≤b by omega)
  rw [he,Nat.add_sub_cancel_left]
  exact P

theorem divisible_layer (H : Strict a b c) (ht : 0<t)
    (he : deficit a b c=b+(a-2)*k) (hb : b=t*k) : SpanAt a b c :=
  full_charge (w:=0) H ht he hb (by rw [Nat.mul_zero,Nat.zero_mul];omega)

#print axioms mixed_prices
#print axioms two_prices
#print axioms canonical_prices
#print axioms full_charge
#print axioms divisible_layer
end RectangularH3.Wide29
