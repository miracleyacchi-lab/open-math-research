import EarlyActiveGate0338
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Bounded offsets with genuine owner/load variables. The denominator
and every receiving donor refer to the original ActivePermutation gate;
a numerical rank formula alone cannot supply these. -/
theorem variable_active_of_roster1015 {a m p t K : ℕ}
    (ha : 7≤a) (hm : 4*(a*a)≤m) (hp : p≤1)
    (ht : 6≤t) (ht' : t≤2*a-4)
    (u : Fin a → ℕ) (ρ : Fin a ≃ Fin a)
    (hU : ∀i,1≤u i ∧ u i≤(t+2*p+3)/4)
    (hWidth : ∀i,2*(u i+u (finRotate a i)-p)≤t+2)
    (hPrevWidth : ∀g,2*(u g+u ((finRotate a).symm g)-p)≤t+2)
    (htotal : (∑i,u i)=K)
    (hK : ∀g,u g+u ((finRotate a).symm g)≤K)
    (hLeg : ∀ i,i≠ρ i ∧ finRotate a i≠ρ i)
    (hSize : ∀g,2*(u (ρ.symm g)+u (finRotate a (ρ.symm g))-p)+1+
      (u g+u ((finRotate a).symm g)-p)≤a-2+t)
    (hPay : ∀ g,t≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p))
    (hr : expected a (2*m+p) (2*m+p+a-2+t)=a*m+K) :
    activePermutationHit0338 a (2*m+p) (2*m+p+a-2+t) := by
  unfold activePermutationHit0338
  rw [hr]
  let M (i : Fin a):=m+u i
  let d (i : Fin a):=u i+u (finRotate a i)-p
  have hAA : a≤a*a := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤a by omega)
  have hR : (∑ i,M i)=a*m+K := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW (i : Fin a) : activeWidth0338 M (2*m+p) i=d i := by
    unfold activeWidth0338
    dsimp only [M,d]
    omega
  have huA (i : Fin a) : u i≤a := by have h := hU i; omega
  have hD (i : Fin a) : 2*d i≤t+2 := hWidth i
  have hPrev (g : Fin a) : 2*(u g+u ((finRotate a).symm g)-p)≤t+2 := hPrevWidth g
  refine ⟨M,ρ,hR,hLeg,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hW]
    have hd := hD i
    dsimp [M]
    omega
  · intro g
    have hg := huA g
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    rw [hW]
    have h := hD (ρ.symm g)
    have hprev := hPrev g
    have hsz : 2*d (ρ.symm g)+1+(u g+u ((finRotate a).symm g)-p)≤a-2+t := hSize g
    have h1 := hU g
    have h2 := hU ((finRotate a).symm g)
    dsimp [M]
    omega
  · intro g
    let i := ρ.symm g
    let T := 2*m+p+a-2+t-(M g+M ((finRotate a).symm g))
    let D := d i
    let U := u g
    let V := u ((finRotate a).symm g)
    have hu:=hU g
    have hv:=hU ((finRotate a).symm g)
    have hDi := hD i
    have hprev := hPrev g
    have hUi := huA i
    have hU' := huA g
    have hT : T=a-2+t-(U+V-p) := by
      dsimp [T,M,U,V]; omega
    have hTpos : 0<T := by rw [hT]; dsimp[U,V]; omega
    have hTb : T≤3*a := by rw [hT]; omega
    have hDT : D+1+2≤T := by rw [hT]; dsimp[D,U,V]; omega
    have hDA : D+1≤a := by dsimp[D]; omega
    have hN : u i+T-1≤4*a := by omega
    have hcost : (D+1)*(u i+T-1) ≤ a*(4*a) := Nat.mul_le_mul hDA hN
    have hcost2 : U*T≤a*(3*a) := Nat.mul_le_mul hU' hTb
    have hS : (D+1)*m+2*m≤T*m := by
      rw [←Nat.add_mul]
      exact Nat.mul_le_mul_right m hDT
    have hcostE : a*(4*a)+a*(3*a)=7*(a*a) := by ring
    have hsum : (D+1)*(m+u i+T-1)+U*T≤m*T := by
      have h1 : m+u i+T-1=m+(u i+T-1) := by omega
      rw [h1,Nat.mul_add,Nat.mul_comm m T]
      omega
    have hQ : ((m+u i+T-1)/T)*T≤m+u i+T-1 := Nat.div_mul_le_self _ _
    have hq := Nat.mul_le_mul_left (D+1) hQ
    have hmul : ((D+1)*((m+u i+T-1)/T))*T≤(2*m+p-M g)*T := by
      rw [Nat.mul_assoc]
      apply hq.trans
      have hR' : (2*m+p-M g)+U=m+p := by dsimp[M,U]; omega
      have hRmul : ((2*m+p-M g)+U)*T=(m+p)*T := by rw [hR']
      rw [Nat.add_mul,Nat.add_mul] at hRmul
      omega
    change (activeWidth0338 M (2*m+p) i+1)*((M i+T-1)/T)≤2*m+p-M g
    rw [hW]
    exact Nat.le_of_mul_le_mul_right hmul hTpos
  · intro g
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate a).symm g)
    let D := d i
    have hU' := hU g
    have hV' := hU ((finRotate a).symm g)
    have hPay' : t≤U+V-p+D := hPay g
    have ham : 7*m≤a*m := Nat.mul_le_mul_right m ha
    have hK' : U+V≤K := hK g
    change (((2*m+p-(m+U))*(2*m+p+a-2+t-((m+U)+(m+V))) : ℕ):ℤ) -
      (((a*m+K)-(m+U)-(m+V) : ℕ):ℤ) ≤
      ((activeWidth0338 M (2*m+p) i * (m+u i) : ℕ):ℤ)
    rw [hW]
    change _ ≤ ((D*(m+u i):ℕ):ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub (show m+U≤2*m+p by dsimp[U];omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+p+a-2+t by dsimp[U,V];omega),
      Nat.cast_sub (show m+V≤a*m+K-(m+U) by dsimp[U,V];omega),
      Nat.cast_sub (show m+U≤a*m+K by dsimp[U];omega)]
    push_cast
    rw [Nat.cast_sub (show 2≤2*m+p+a by omega)]
    push_cast
    have hDiff : 0≤(m:ℤ)*((U:ℤ)+V-p+D-t) :=
      mul_nonneg (Int.natCast_nonneg _) (by dsimp[U,V] at *;omega)
    have hConst : 0≤((U:ℤ)-p)*(a-2+t+p-U-V) :=
      mul_nonneg (by dsimp[U];omega) (by dsimp[U,V];omega)
    have hPos : 0≤(D:ℤ)*(u i : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hRest : (U:ℤ)+V≤K := by omega
    nlinarith only [hDiff,hConst,hPos,hRest]

#print axioms variable_active_of_roster1015
end RectangularH3.Backwards107
