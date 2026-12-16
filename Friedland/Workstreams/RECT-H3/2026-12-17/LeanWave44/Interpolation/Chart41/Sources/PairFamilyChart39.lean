import PairFamilyReal39
import PairDualRates39
import PairDualPrices39


/-! Perfect price, with exterior strips and corners all supplied by
the same global ambient rank. No arithmetic test is used as a substitute
for existence of the parameter point. -/
namespace RectangularH3.Split26.Pair39.Discount
open Middle34
variable {a b q c R d u n j : ℕ}
set_option maxHeartbeats 2200000

theorem ticket (hj : 2≤j) (hq : 6≤q) :
    3≤j*(q-1)+1 ∧ q≤j*(q-1) ∧ q+j*(q-1)≤(j+1)*q ∧
    q+j*(q-1)≤(j*(q-1)+1)*q ∧
    (j+1)*(j*(q-1)+1)*q=j*(q-1)*(j+1+(j*(q-1)+1)-2)+q*(j*(q-1)+(j+1)) := by
  have h : j*(q-1)+j=j*q := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,show q-1+1=q by omega]
  have h₁ : j≤j*(q-1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show 1≤q-1 by omega)
  have h₂ := Nat.mul_le_mul_right (q-1) hj
  have h₃ : q+j*(q-1)≤(j+1)*q := by rw [Nat.add_mul,Nat.one_mul]; omega
  refine ⟨by omega,by omega,h₃,h₃.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  rw [show j+1+(j*(q-1)+1)-2=j*q by omega]
  ring

theorem packet (hj : 2≤j) (hq : 6≤q) (ha : j+1≤a) (hb : j*(q-1)+1≤b)
    (vol : a*b*q≤j*(q-1)*(a+b-2)+q*R) :
    Wide29.Piece a q b R (j*(q-1)) := by
  obtain ⟨hB,hp,h₁,h₂,hz⟩ := ticket hj hq
  exact Dual.perfect_piece (by omega) hB ha hb (by omega)
    hp h₁ h₂ hz (All.seed hj hq) vol

theorem insert_packet (hj : 2≤j) (hq : 6≤q) (ha : j+1≤a) (hb : j*(q-1)+1≤b)
    (vol : a*b*q≤j*(q-1)*(a+b-2)+q*R) (base : Fits a b R d u)
    (width : c=d+q*n) (count : u+j*(q-1)*n≤R) : GridSpan a b c R := by
  have part : Fits a b R q (j*(q-1)) := fun _ => packet hj hq ha hb vol
  rw [width]
  exact (base.add (part.copies n)).grid count

theorem full_grid (hs : Strict a b c)
    (hj : 2≤j) (hq : 6≤q) (ha : j+1≤a) (hb : j*(q-1)+1≤b)
    (hc : q ∣ c) (hr : q*expected a b c=j*(q-1)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hB,hp,h₁,h₂,hz⟩ := ticket hj hq
  exact Dual.exact_grid hs (by omega) hB ha hb (by omega) hp h₁ h₂ hz
    (All.seed hj hq) hc hr

theorem double_piece (hq : 6≤q) (ha : 3≤a) (hb : 2*q-1≤b)
    (vol : a*b*q≤(2*q-2)*(a+b-2)+q*R) : Wide29.Piece a q b R (2*q-2) := by
  have he : 2*q-2=2*(q-1) := by omega
  rw [he] at vol ⊢
  exact packet (j:=2) le_rfl hq ha (by omega) vol

#print axioms ticket
#print axioms packet
#print axioms insert_packet
#print axioms full_grid
#print axioms double_piece
end RectangularH3.Split26.Pair39.Discount


/-! Match three owner discounts at the same leading slope. Every
integer width in the stated sum interval is covered; there is no gcd
condition on the width or integrality assumption on the total price. -/
namespace RectangularH3.Split26.Pair39.Discount
open _root_.RectangularH3.Split26.Pair39.Dual
variable {a b c j R L U M V X Y n m r q : ℕ}
set_option maxHeartbeats 1800000

theorem interval (hj : 2≤j) (ha : j+1≤a)
    (hl : 6≤L) (hu : L≤U) (hb : j*(U-1)+1≤b)
    (cost : a*b*L+j*(a+b-2)≤j*L*(a+b-2)+L*R) :
    Interval a b R j j L U := by
  refine ⟨hu,?_⟩
  intro q hq hq'
  have hp : j*(q-1)+j=j*q := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,show q-1+1=q by omega]
  have hb' := Nat.mul_le_mul_left j (Nat.sub_le_sub_right hq' 1)
  exact ⟨j*(q-1),hp,fun _ => packet hj (by omega) ha (by omega)
    (paid_from_left (by omega) hq hp cost)⟩

theorem triple_grid (hj : 2≤j) (ha : 2*j≤a)
    (hl : 2≤L) (hu : L≤U) (hb : j*(U-1)+1≤b)
    (hm : 6≤M) (hv : M≤V) (hb' : j*(V-1)+1≤b)
    (hx : 2*j<X) (hy : X≤Y) (hb'' : Y-2*j+2≤b)
    (cost : a*b*L+(j-1)*(a+b-2)≤j*L*(a+b-2)+L*R)
    (cost' : a*b*M+j*(a+b-2)≤j*M*(a+b-2)+M*R)
    (cost'' : a*b*X+j*(2*j-2)*(a+b-2)≤j*X*(a+b-2)+X*R)
    (lo : L*n+M*m+X*r≤c) (hi : c≤U*n+V*m+Y*r)
    (bill : j*c≤R+((j-1)*n+j*m+j*(2*j-2)*r)) :
    GridSpan a b c R := by
  have v₁ := single_interval hj (by omega) hl hu hb cost
  have v₂ := interval hj (by omega) hm hv hb' cost'
  have v₃ := large_interval hj ha hx hy hb'' cost''
  exact (((v₁.copies n).add (v₂.copies m)).add (v₃.copies r)).grid lo hi bill

#print axioms interval
#print axioms triple_grid
end RectangularH3.Split26.Pair39.Discount
