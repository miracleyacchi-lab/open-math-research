import SplitPrices42

/-! The integer prices for a second handoff. No rank or spanning claim
is inferred merely from these inequalities. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double
open scoped Nat
variable {b c m K D l s t w r : ℕ}

structure Prices (b c m K D l s t w r : ℕ) : Prop where
  hD : 1≤D
  hK : D+3≤K
  hb : b=K+D
  hm : m=b+D
  hc : c=m+l
  hs : 1≤s
  ht : 1≤t
  lm : l≤m
  kw : K*l=(D+4)*m+2+w
  kr : w+s*(D+1)=m+(D+1)+r
  hw : 0<w
  hr : 0<r
  toB : w≤s*(D+1)
  toA : r≤t*D
  fromH : w+3+t*D≤K+l
  headB : K*s+2*(D+1)+(l-s)≤2*(m+1)+w
  headA : K*t+2*D+(l-t)≤2*m+r
  tail : l+s+t≤m+1
  cut : (D+3)*(m+1)<K*(l-t)

theorem exact_budget (P : Prices b c m K D l s t w r) (h : 3*(w+2)≤b+c+4) :
    expected 6 b c=3*m+1 := by
  have hx : 2*b*c=m*(b+c+4)+(w+2) := by
    have hp := P.kw
    rw [P.hc,P.hm,P.hb]
    rw [P.hm,P.hb] at hp
    nlinarith only [hp]
  unfold expected
  rw [show 6+b+c-2=b+c+4 by omega]
  have hd : 0<b+c+4 := by omega
  have ht : 6*b*c=(b+c+4)*(3*m)+3*(w+2) := by nlinarith only [hx]
  apply Nat.le_antisymm
  · apply (_root_.ceilDiv_le_iff_le_mul hd).mpr
    rw [Nat.mul_succ]
    omega
  by_contra! h
  have he := (_root_.ceilDiv_le_iff_le_mul hd).mp (show 6*b*c ⌈/⌉ (b+c+4)≤3*m by omega)
  omega

theorem inside (P : Prices b c m K D l s t w r) :
    (D+2)*m<K*(l-s) ∧
    (D+2)*m<(K-1)*(l-1) ∧
    (K-1)*(l-1)-(D+2)*m+D*t≤2*m ∧
    D+1≤l-s ∧ D+1≤l-t ∧
    l≤b-s+(D+1) ∧ l≤b-t+(D+1) := by
  have hd := P.hD
  have hk := P.hK
  have hb := P.hb
  have hm := P.hm
  have hh := P.headB
  have hl := P.lm
  have hs := P.hs
  have ht := P.ht
  have hf := P.fromH
  have hr := P.tail
  have hw := P.hw
  have he := P.kw
  have hp := P.cut
  have h₁ : (D+2)*m<K*(l-s) := by
    have h' : K*l=(D+2)*m+2*(m+1)+w := by rw [he];ring
    rw [Nat.mul_sub]
    omega
  have h₂ : (K-1)*(l-1)+l+K=K*l+1 := by
    have h' : 1≤l := by
      by_contra! hx
      rw [show l=0 by omega,mul_zero] at he
      omega
    have hx : (K-1)*(l-1)+(l-1)=K*(l-1) := by
      rw [←Nat.succ_mul,show (K-1).succ=K by omega]
    have hy : K*(l-1)+K=K*l := by
      rw [←Nat.mul_succ,show (l-1).succ=l by omega]
    omega
  have h₃ : K*l=(D+2)*m+2*(m+1)+w := by rw [he];ring
  have h₄ : D+1≤l-s := by
    by_contra! hx
    have hn := Nat.mul_le_mul (show K≤m by omega) (show l-s≤D+2 by omega)
    rw [Nat.mul_comm m] at hn
    omega
  have h₅ : D+1≤l-t := by
    by_contra! hx
    have hn := Nat.mul_le_mul (show K≤m+1 by omega) (show l-t≤D+3 by omega)
    rw [Nat.mul_comm (m+1)] at hn
    omega
  rw [Nat.mul_comm D t]
  omega

theorem valid_ray (hD : 14≤D) :
    Strict 6 (3*D-1) (6*D+9) ∧
    expected 6 (3*D-1) (6*D+9)=12*D-2 ∧
    Prices (3*D-1) (6*D+9) (4*D-1) (2*D-1) D (2*D+10) 3 1 (3*D-8) (D-5) ∧
    ∀ u, ¬ Split.Prices (3*D-1) (6*D+9) (4*D-1) (2*D-1) D (2*D+10) u (3*D-8) := by
  let d := D-14
  have h : D=d+14 := by unfold d;omega
  have P : Prices (3*D-1) (6*D+9) (4*D-1) (2*D-1) D (2*D+10) 3 1 (3*D-8) (D-5) := by
    constructor <;> try omega
    · rw [h,show 2*(d+14)-1=2*d+27 by omega,show 4*(d+14)-1=4*d+55 by omega,
        show 3*(d+14)-8=3*d+34 by omega]
      ring
    rw [h,show 2*(d+14)-1=2*d+27 by omega,show 4*(d+14)-1=4*d+55 by omega,
      show 2*(d+14)+10-1=2*d+37 by omega]
    nlinarith
  refine ⟨⟨by omega,by omega,by omega,?_⟩,?_,P,?_⟩
  · unfold Upper;omega
  · rw [Double.exact_budget P (by omega)];omega
  intro u hu
  have hu' := hu.budget
  have ha := hu.fromA
  have hx : 3≤u := by
    by_contra! hx
    have hy := Nat.mul_le_mul_right (D+1) (show u≤2 by omega)
    omega
  have hy := Nat.mul_le_mul_right (D+1) hx
  omega

#print axioms exact_budget
#print axioms inside
#print axioms valid_ray
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double
