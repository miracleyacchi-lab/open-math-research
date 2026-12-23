import P46RankTopScope1059
import P43VariableAllScope1015
import Mathlib.Tactic.Ring
namespace RectangularH3.Backwards107
open scoped Nat

/-- On the still relevant part of the old positive-diagonal geometry,
a remaining true Scope point must fail the exact rank-rounding test.
This is stronger than a coarse cubic width bound. -/
theorem p46_outer_rounding_residual1059 {a b c : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (ht : 9≤c-L a b) (ht' : c-L a b≤2*a-12)
    (hp : scopeAfterBalancedVariable1059 a b c) :
    let t:=c-L a b
    let δ:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
    1≤δ ∧ δ*(a+b+c-2)≤a*t*(2*a-4+t) := by
  let m:=b/2
  let p:=b%2
  let t:=c-L a b
  let δ:=4-(4*((a*(2*b+t)+3)/4)-a*(2*b+t))
  have hb' : b=2*m+p := by dsimp[m,p];omega
  have hP : p≤1 := by dsimp[p];omega
  have hm : 200*a≤m := by omega
  have haM : 4*(a*a)≤m := by
    exact (show 4*(a*a)≤200*a by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right a (show 4*a≤200 by omega)).trans hm
  have hC : c=a+b-2+t := by dsimp[t];unfold L at *;omega
  have hd : 1≤δ := by dsimp[δ];omega
  refine ⟨hd,?_⟩
  by_contra! h
  have ht0 : 1≤t := by omega
  have hA : a≤b := by omega
  have hg : a*t*(2*a-4+t)<δ*(a+b+(a+b-2+t)-2) := by rw [←hC];exact h
  have hr := (early_rounding_exact0058 (a:=a) (b:=b) (t:=t)
      (by omega) hA ht0).mpr hg
  change expected a b (a+b-2+t)=(a*(2*b+t)+3)/4 at hr
  rw [hb',show a+(2*m+p)-2+t=2*m+p+a-2+t by omega,
    show a*(2*(2*m+p)+t)+3=(a*(2*p+t)+3)+(a*m)*4 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0<4)] at hr
  have hScope := hp.1.1.1
  rw [hC,hb',show a+(2*m+p)-2+t=2*m+p+a-2+t by omega] at hScope
  have ht6 : 6≤t := by dsimp[t];omega
  have ht12 : t≤2*a-12 := ht'
  exact p43_variable_all_no_scope_of_rank1015 (a:=a) (m:=m) (p:=p) (t:=t)
    (by omega) hP ht6 ht12 haM (hr.trans (Nat.add_comm _ _)) hScope

theorem p46_outer_ninth_residual1059 {a b c : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hb : 400*a≤b)
    (hc : c=L a b+9) (hp : scopeAfterBalancedVariable1059 a b c) :
    42≤a ∧ (4-(4*((a*(2*b+9)+3)/4)-a*(2*b+9)))=1 ∧
      a+b+c-2≤a*9*(2*a+5) := by
  obtain ⟨hd,hcost⟩ := p46_outer_rounding_residual1059 ha ha' hb
    (by omega) (by omega) hp
  have ht : c-L a b=9 := by omega
  rw [ht] at hd hcost
  rw [show 2*a-4+9=2*a+5 by omega] at hcost
  let δ := 4-(4*((a*(2*b+9)+3)/4)-a*(2*b+9))
  have hd' : 1≤δ := hd
  have hcost' : δ*(a+b+c-2)≤a*9*(2*a+5) := hcost
  have hD : 800*a≤a+b+c-2 := by unfold L at hc;omega
  have hcap : a*9*(2*a+5)≤891*a := by
    calc
      _ ≤ a*9*99 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hd1 : δ=1 := by
    by_contra! hh
    have hM := Nat.mul_le_mul (show 2≤δ by omega) hD
    have hR : 2*(800*a)=1600*a := by ring
    omega
  have hA : 42≤a := by
    by_contra! hh
    have hl : a*9*(2*a+5)≤783*a := by
      calc
        _ ≤ a*9*87 := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have hM := Nat.mul_le_mul (show 1≤δ by omega) hD
    rw [Nat.one_mul] at hM
    omega
  refine ⟨hA,hd1,?_⟩
  simpa only [hd1,Nat.one_mul] using hcost'

#print axioms p46_outer_rounding_residual1059
#print axioms p46_outer_ninth_residual1059
end RectangularH3.Backwards107
