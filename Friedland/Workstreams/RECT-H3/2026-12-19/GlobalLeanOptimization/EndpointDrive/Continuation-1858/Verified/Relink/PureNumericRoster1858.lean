import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Exact finitely indexed integer roster consumed by the already verified
physical pure-cyclic transport. No array rank or local geometric condition is
hidden in this interface. A general width-class condition replaces parity
or a fixed number of classes. -/
structure PureNumericRoster1858 (a b c r : ℕ) where
  ha : 8 ≤ a
  k : ℕ
  M : Fin a → ℕ
  hR : (∑ i, M i)=r
  d : Fin a → Fin k
  Q : Fin k → Fin a → ℕ
  n : Fin k → ℕ
  w : Fin k → ℕ
  Smax : Fin k → ℕ
  Qmax : Fin k → ℕ
  cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j}
  hn : ∀ j, 4 ≤ n j
  hna : ∀ j, n j ≤ a
  hS : ∀ j i, M (cls j i).val ≤ Smax j
  hQ : ∀ j g, Q j g ≤ Qmax j
  balance : ∀ j, (∑ i, M (cls j i).val) = ∑ g, Q j g
  hminS : ∀ j i, (((a+n j-1)/n j)+1)*(2*(w j+1)-1) ≤ M (cls j i).val
  hminQ : ∀ j g, 2*(2*(w j+1)-1) ≤ Q j g
  h₁ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(Smax j+2*Qmax j) ≤ ∑ g, Q j g
  h₂ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(2*Smax j+Qmax j) ≤ ∑ g, Q j g
  bm : ∀ g, M g ≤ b
  ct : ∀ g, M g + M ((finRotate a).symm g) < c
  full : ∀ g, b ≤ M g + M ((finRotate a).symm g)
  weights : ∀ i, w (d i) = M i + M (finRotate a i) - b
  hsize : ∀ g j, 2*w j+1 ≤ c-(M g+M ((finRotate a).symm g))
  hK : ∀ g, (∑ j, (w j+1)*
    ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g))))) ≤ b-M g
  hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
    (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ) ≤ ∑ j, (w j*Q j g : ℕ)

theorem grid_of_pure_numeric_roster1858 {a b c r : ℕ}
    (h : PureNumericRoster1858 a b c r) : GridSpan a b c r :=
  grid_of_pure_numeric_transport102 h.ha h.M h.hR h.d h.Q h.n h.w h.Smax h.Qmax h.cls
    h.hn h.hna h.hS h.hQ h.balance h.hminS h.hminQ h.h₁ h.h₂ h.bm h.ct h.full h.weights h.hsize h.hK h.hX

#print axioms grid_of_pure_numeric_roster1858
end RectangularH3.EarlyTransport46
