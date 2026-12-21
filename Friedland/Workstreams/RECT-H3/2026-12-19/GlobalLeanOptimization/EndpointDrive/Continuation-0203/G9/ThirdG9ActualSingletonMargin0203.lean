import ThirdG9BridgeCost
import ThirdG8RectangleCost2342
import ThirdG9DisjointBridgeBudget0027
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.ThirdG9

/-- The actual singleton quotient has dimensions a−1 and b−1; its
R−1 ordinary radial labels and (t−1)(L−t) delivered tests exhaust
their product under the original gap-equality budget. -/
theorem g9_literal_singleton_budget0203 (a b L t R : ℤ)
    (hL : L=a+b-2) (hGap : R+t*(L-t+1)=a*b) :
    (R-1)+(t-1)*(L-t) = (a-1)*(b-1) := by
  rw [hL] at hGap ⊢
  nlinarith only [hGap]

/-- The singleton recipient's remaining first/second dimensions are A
and B. The original complete-donor bound pays the rank-two bridge's
one-unit deficit uniformly when A≥2t, even off the minimum width A=2t. -/
theorem g9_singleton_width_margin0203 (t r A B : ℚ)
    (ht : 0<t) (hr : 0≤r) (hx : 2≤2*t-r) (hA : 2*t≤A) (hAB : A≤B) :
    1 ≤ (A-r)*(B-r) - ((A+B-t)/t)*(2*t-r)^2/4 := by
  let x := 2*t-r
  let w := B-A
  let s := A-2*t
  have hs : 0≤s := by dsimp [s]; linarith
  have hw : 0≤w := by dsimp [w]; linarith
  have hx' : 2≤x := hx
  have hxt : x≤2*t := by dsimp [x]; linarith
  have hbase := singleton_normalized_bridge_margin ht hx' hxt hw
  have hratio : 0≤1-x/(2*t) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0<2*t)).mpr
    linarith
  have hx0 : 0≤x := by linarith
  have hnon : 0 ≤ s*(x+w+s+x*(1-x/(2*t))) :=
    mul_nonneg hs (add_nonneg (add_nonneg (add_nonneg hx0 hw) hs) (mul_nonneg hx0 hratio))
  have hEq :
      (A-r)*(B-r)-((A+B-t)/t)*(2*t-r)^2/4 =
      (x^2+x*w-(3+w/t)*x^2/4) + s*(x+w+s+x*(1-x/(2*t))) := by
    dsimp [x,w,s]
    field_simp [ht.ne']
    ring
  rw [hEq]
  linarith

/-- Pay the exact integer half-rank loss, not an inflated rank-two
charge. A,B and D describe the original singleton recipient after its
owner has been quotiented, with the literal D=(t−1)(A+B−t). -/
theorem g9_singleton_exact_rect_loss0203 (t r A B : ℤ)
    (ht : 2≤t) (hr : 2≤r) (hx : r+2≤2*t) (hA : 2*t≤A) (hAB : A≤B) :
    let D : ℚ := ((t:ℚ)-1)*((A:ℚ)+B-t)
    let σ : ℚ := ((g8RectangleCost2342 t r : ℚ)-t)/((t:ℚ)*((t:ℚ)-1))
    D*(1-σ)+1 ≤ ((A:ℚ)-r)*((B:ℚ)-r) := by
  dsimp only
  have htQ : (2:ℚ)≤t := by exact_mod_cast ht
  have hrQ : (0:ℚ)≤r := by exact_mod_cast (show 0≤r by omega)
  have hxQ : (2:ℚ)≤2*(t:ℚ)-r := by
    have h : (r:ℚ)+2≤2*(t:ℚ) := by exact_mod_cast hx
    linarith
  have hAQ : 2*(t:ℚ)≤A := by exact_mod_cast hA
  have hABQ : (A:ℚ)≤B := by exact_mod_cast hAB
  have h0 := g9_singleton_width_margin0203 (t:ℚ) (r:ℚ) (A:ℚ) (B:ℚ)
    (by linarith) hrQ hxQ hAQ hABQ
  let p : ℚ := (t-r/2 : ℤ)
  let q : ℚ := (t-(r+1)/2 : ℤ)
  have hpq : p+q=2*(t:ℚ)-r := by
    dsimp [p,q]
    exact_mod_cast (show t-r/2+(t-(r+1)/2)=2*t-r by omega)
  have hprod : p*q ≤ (2*(t:ℚ)-r)^2/4 := by
    nlinarith only [sq_nonneg (p-q),congrArg (fun x : ℚ => x^2) hpq]
  have hcoef : 0≤((A:ℚ)+B-t)/(t:ℚ) := by
    exact div_nonneg (by linarith) (by linarith)
  have hle := mul_le_mul_of_nonneg_left hprod hcoef
  have hR : (g8RectangleCost2342 t r:ℚ) = (t:ℚ)^2-p*q := by
    unfold g8RectangleCost2342
    rw [max_eq_right (by omega : 0≤t-r/2),max_eq_right (by omega : 0≤t-(r+1)/2)]
    push_cast
    dsimp [p,q]
    push_cast
    ring
  rw [hR]
  have hnorm :
    ((t:ℚ)-1)*((A:ℚ)+B-t)*(1-((t:ℚ)^2-p*q-t)/((t:ℚ)*((t:ℚ)-1))) =
      (((A:ℚ)+B-t)/(t:ℚ))*(p*q) := by
    field_simp [(show (t:ℚ)≠0 by linarith),(show (t:ℚ)-1≠0 by linarith)]
    ring
  rw [hnorm]
  linarith

/-- Pointwise singleton strict budget on the nonflat rank cone. This
supplies the numeric hMargin in the actual normalized bridge budget,
not hJ: the original ordinary and four special charts must still be
joined on disjoint original raw variables at the same form. -/
theorem g9_singleton_nonflat_occupied_budget0203
    (A B r t N D : ℕ)
    (hr : 2≤r) (ht : 2≤t) (hx : r+2≤2*t) (hA : 2*t≤A) (hAB : A≤B)
    (hN : 3≤N) (hD : 1≤D) (hDim : N+D=A*B)
    (hCount : (D:ℤ)=(t-1:ℤ)*((A:ℤ)+B-t))
    (ordinary special actualCodim : ℚ)
    (hOrd : ((N-3 : ℕ):ℚ)+(D-1 : ℕ) -
      (D:ℚ)*(1-((g8RectangleCost2342 t r:ℚ)-t)/((t:ℚ)*((t:ℚ)-1))) ≤ ordinary)
    (hSpecial : min (4:ℚ) (r+1) ≤ special)
    (hJoin : ordinary+special ≤ actualCodim) :
    (((r*(A+B-r)-1 : ℕ)):ℚ) < actualCodim := by
  have hR : 0<r := by omega
  have hRA : r≤A := by omega
  have hRB : r≤B := by omega
  have hm : (D:ℚ)*(1-((g8RectangleCost2342 t r:ℚ)-t)/((t:ℚ)*((t:ℚ)-1)))+1 ≤
      ((A:ℚ)-r)*((B:ℚ)-r) := by
    have h := g9_singleton_exact_rect_loss0203 (t:ℤ) (r:ℤ) (A:ℤ) (B:ℤ)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hc : (D:ℚ)=((t:ℚ)-1)*((A:ℚ)+B-t) := by exact_mod_cast hCount
    rwa [hc]
  apply g9_dp_disjoint_normalized_bridge_budget0027 A B r N D hR hRA hRB hN hD
    hDim _ ordinary special actualCodim hOrd hSpecial hJoin
  have hmin : (1:ℚ) ≤ min ((r:ℚ)-1) 2 := by
    have hrQ : (2:ℚ)≤r := by exact_mod_cast hr
    exact le_min (by linarith) (by norm_num)
  linarith only [hm,hmin]

#print axioms g9_literal_singleton_budget0203
#print axioms g9_singleton_width_margin0203
#print axioms g9_singleton_exact_rect_loss0203
#print axioms g9_singleton_nonflat_occupied_budget0203
end RectangularH3.ThirdG9
