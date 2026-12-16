import FourOwnerOddGate

namespace RectangularH3.FourOwner
open scoped Nat

/-- No real division or ceiling oracle is needed for the first-gap
quarter bound, including the smallest allowed first axes. -/
theorem first_gap_quarter {a b c : ℕ} (h : Strict a b c) (hc : c=L a b+1) :
    a*L a b<4*deficit a b c := by
  let l := L a b
  let d := 2*l+1
  let r := expected a b c
  let E := deficit a b c
  have ha := h.first
  have hab := h.ordered₁
  have hl : l+2=a+b := by dsimp [l,L]; omega
  have hD : a+b+c-2=d := by dsimp [d]; omega
  have hr := expected_pos_lt_product h
  have hd : 0<d := by dsimp [d]; omega
  have HR := (ceil_eq_iff hd hr.1).1
    (show a*b*c ⌈/⌉ d=r by unfold r expected; rw [hD])
  have hr0 : r-1+1=r := by dsimp [r]; omega
  have hr' : d*r<a*b*c+d := by
    have hh := Nat.add_lt_add_right HR.1 d
    rwa [← Nat.mul_succ, Nat.succ_eq_add_one, hr0] at hh
  have hR : (r:ℤ)+(E:ℤ)=(a:ℤ)*b := by
    have H : r+E=a*b := by
      dsimp [r,E,deficit]
      omega
    exact_mod_cast H
  have D : (d:ℤ)=2*(l:ℤ)+1 := by dsimp [d]
  have C : (c:ℤ)=(l:ℤ)+1 := by omega
  have R : (d:ℤ)*r < (a:ℤ)*b*c+d := by exact_mod_cast hr'
  have Z : (d:ℤ)*E>(a:ℤ)*b*l-d := by
    have H := congrArg (fun x : ℤ => (d:ℤ)*x) hR
    rw [C] at R
    nlinarith [show (d:ℤ)*(a*b)=(a:ℤ)*b*(2*l+1) by rw [D]; ring]
  have H₁ : 4 ≤ (a:ℤ) := by omega
  have H₂ : 1≤(l:ℤ) := by omega
  have H₃ : 3≤4*(b:ℤ)-d := by omega
  have P := mul_le_mul_of_nonneg_right H₁ (show (0:ℤ)≤l by omega)
  have Q := mul_le_mul_of_nonneg_left H₃ (show 0≤(a:ℤ)*l by positivity)
  have G : 4*(d:ℤ)< (d:ℤ)*(4*(E:ℤ)-(a:ℤ)*l)+4*(d:ℤ) := by
    nlinarith only [P,Q,Z,D,H₂]
  have hmul : 0<(d:ℤ)*(4*(E:ℤ)-(a:ℤ)*l) := by linarith
  have hpos := pos_of_mul_pos_right hmul (by omega : 0≤(d:ℤ))
  change a*l<4*E
  exact_mod_cast (show (a:ℤ)*l<4*(E:ℤ) by omega)

/-- In the large first-axis range, a first-gap negative canonical
interval lies at wide b, exactly as needed for the transport test. -/
theorem negative_first_gap_wide {a b c j : ℕ} (h : Strict a b c)
    (hc : c=L a b+1) (ha : 116≤a)
    (hNeg : j*L a b<deficit a b c)
    (hNext : deficit a b c<(j+1)*(L a b-j)) :
    6*a≤b := by
  let l := L a b
  let E := deficit a b c
  change j*l<E at hNeg
  change E<(j+1)*(l-j) at hNext
  have hQ : a*l<4*E := first_gap_quarter h hc
  have hP : E<(j+1)*l := hNext.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hN : 4*E<(4*(j+1))*l := by
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hP (by decide)
  have hAJ : a<4*(j+1) := Nat.lt_of_mul_lt_mul_right (hQ.trans hN)
  have hj : 29≤j := by omega
  have hjl : j≤l := by
    by_contra! H
    rw [Nat.sub_eq_zero_of_le H.le,Nat.mul_zero] at hNext
    omega
  have hx : j*(j+1)<l := by
    rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul] at hNext
    have he : j*(j+1)=(j+1)*j := Nat.mul_comm ..
    omega
  have hy : 7*a≤j*(j+1) := by
    have H := Nat.mul_le_mul_left j (show 30≤j+1 by omega)
    omega
  have hL : l+2=a+b := by dsimp [l,L]; omega
  omega

#print axioms first_gap_quarter
#print axioms negative_first_gap_wide
end RectangularH3.FourOwner
