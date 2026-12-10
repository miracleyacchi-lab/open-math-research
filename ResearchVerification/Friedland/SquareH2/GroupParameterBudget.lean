import ResearchVerification.Friedland.PairIncidenceArithmetic

/-! Exact natural-number accounting for the three successive
actual pivot stages of the sharp coupled group proof.
There are no hidden independent tensor, matrix inverse or repeated
basis parameters. The previously verified integer codimension
inequality gives the required bound after all truncations are
justified by the genuine rank and carrier constraints. -/

namespace ResearchVerification.Friedland.SquareH2.GroupParameterBudget

def cost (K g m n N p h q s : ℕ) : ℕ :=
  K+q*h+(h*m-q*p)+(s-q)*q+(g-h-(s-q))*h+
    (g-h)*(m-N)+s*(n-h)+(g-s)*(n-(h+1))

theorem cost_bound (K g m n N p h q s : ℕ)
    (hg : 2 ≤ g) (hh : h ≤ g) (hqh : q ≤ h)
    (hqs : q ≤ s) (hs : s ≤ g) (hfail : s-q ≤ g-h)
    (hN : 2*g-1 ≤ N) (hNm : N ≤ m) (hNn : N ≤ n)
    (hp : g+1 ≤ p) (hpm : p ≤ m) :
    cost K g m n N p h q s+g*(g+1) ≤ K+g*(m+n) := by
  have hqp : q*p ≤ h*m := Nat.mul_le_mul hqh hpm
  have hh' : h+1 ≤ n := by omega
  have h₂ : ((cost K g m n N p h q s : ℕ):ℤ)=
      (K:ℤ)+q*h+(h*m-q*p)+(s-q)*q+(g-h-(s-q))*h+
        (g-h)*(m-N)+s*(n-h)+(g-s)*(n-(h+1)) := by
    unfold cost
    push_cast [Nat.cast_sub hqp,Nat.cast_sub hqs,Nat.cast_sub hh,
      Nat.cast_sub hfail,Nat.cast_sub hNm,Nat.cast_sub hs,
      Nat.cast_sub hh',Nat.cast_sub (show h ≤ n by omega)]
    ring
  have hg' : (2:ℤ) ≤ g := by exact_mod_cast hg
  have hh₁ : (h:ℤ) ≤ g := by exact_mod_cast hh
  have hq₁ : (q:ℤ) ≤ h := by exact_mod_cast hqh
  have hq₂ : (q:ℤ) ≤ s := by exact_mod_cast hqs
  have hs' : (s:ℤ) ≤ g := by exact_mod_cast hs
  have hN' : 2*(g:ℤ)-1 ≤ N := by
    have H : ((2*g-1 : ℕ):ℤ) ≤ N := by exact_mod_cast hN
    push_cast [Nat.cast_sub (show 1 ≤ 2*g by omega)] at H
    exact H
  have hp' : (g:ℤ)+1 ≤ p := by exact_mod_cast hp
  have H := PairIncidenceArithmetic.pencil_codimension
    (g:ℤ) (N:ℤ) (p:ℤ) (h:ℤ) (q:ℤ) (s:ℤ)
    hg' hh₁ (by positivity) hq₁ hq₂ hs' hN' hp'
  have hhcast : ((cost K g m n N p h q s : ℕ):ℤ)+g*(g+1) ≤
      (K:ℤ)+g*(m+n) := by
    rw [h₂]
    nlinarith only [H]
  exact_mod_cast hhcast

#print axioms cost_bound

end ResearchVerification.Friedland.SquareH2.GroupParameterBudget
