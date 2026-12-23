import BalancedActivePerm1059
import EarlyActiveGate0338
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- Bounded offsets with genuine owner/load variables. The denominator
and every receiving donor refer to the original ActivePermutation gate;
a numerical rank formula alone cannot supply these. -/
theorem variable_balanced_grid_of_roster1059 {a m p t K : ℕ}
    (ha : 7≤a) (hm : 4*((a+t)*(a+t))≤m) (hp : p≤1)
    (ht : 6≤t)
    (u : Fin a → ℕ) (ρ : Fin a ≃ Fin a)
    (hU : ∀i,1≤u i ∧ u i≤(t+2*p+3)/4)
    (hWidth : ∀i,2*(u i+u (finRotate a i)-p)≤t+2)
    (hPrevWidth : ∀g,2*(u g+u ((finRotate a).symm g)-p)≤t+2)
    (htotal : (∑i,u i)=K)
    (hK : ∀g,u g+u ((finRotate a).symm g)≤K)
    (hLeg : ∀ i,i≠ρ i ∧ finRotate a i≠ρ i)
    (hPay : ∀ g,t≤(u g+u ((finRotate a).symm g)-p)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-p))
    (hr : expected a (2*m+p) (2*m+p+a-2+t)=a*m+K) :
    GridSpan a (2*m+p) (2*m+p+a-2+t) (expected a (2*m+p) (2*m+p+a-2+t)) := by
  rw [hr]
  let M (i : Fin a):=m+u i
  let d (i : Fin a):=u i+u (finRotate a i)-p
  let N := a+t
  have hN : 1≤N := by dsimp[N]; omega
  have hNN : N≤N*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N hN
  have hmN : 4*(N*N)≤m := hm
  have hN_m : N≤m := by omega
  have hR : (∑ i,M i)=a*m+K := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW (i : Fin a) : activeWidth0338 M (2*m+p) i=d i := by
    unfold activeWidth0338
    dsimp only [M,d]
    omega
  have huA (i : Fin a) : u i≤N := by have h := hU i; dsimp [N]; omega
  have hD (i : Fin a) : 2*d i≤t+2 := hWidth i
  have hPrev (g : Fin a) : 2*(u g+u ((finRotate a).symm g)-p)≤t+2 := hPrevWidth g
  apply grid_of_balanced_permutation1059 (by omega) M hR (fun i=>i) (activeWidth0338 M (2*m+p)) ρ hLeg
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
  · intro i; rfl
  · intro g
    rw [hW]
    let i := ρ.symm g
    let D := d i
    let T := 2*m+p+a-2+t-(M g+M ((finRotate a).symm g))
    have hDi := hD i
    have hprev := hPrev g
    have hU1 := hU g
    have hU2 := hU ((finRotate a).symm g)
    have hP : 0<D+1 := Nat.succ_pos _
    have hDT : D+1+2≤T := by dsimp[D,T,M]; omega
    have hDN : D+1≤N := by dsimp[D,N]; omega
    have hprod : (D+1)*(D+1)≤M i := by
      apply (Nat.mul_le_mul hDN hDN).trans
      dsimp[M]
      omega
    have hq : D+1≤ M i/(D+1) :=
      (Nat.le_div_iff_mul_le hP).2 hprod
    have hr0 := Nat.mod_lt (M i) hP
    have hdiv := Nat.div_add_mod (M i) (D+1)
    have hmul : (M i/(D+1))*(D+1+1)≤(M i/(D+1))*T :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    rw [Nat.mul_comm (D+1)] at hdiv
    change M i≤(M i/(D+1))*T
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
    have hTb : T≤N := by rw [hT]; dsimp[N]; omega
    have hDT : D+1+2≤T := by rw [hT]; dsimp[D,U,V]; omega
    have hDA : D+1≤N := by dsimp[D,N]; omega
    have hNT : u i+T-1≤2*N := by omega
    have hcost : (D+1)*(u i+T-1) ≤ N*(2*N) := Nat.mul_le_mul hDA hNT
    have hcost2 : U*T≤N*N := Nat.mul_le_mul hU' hTb
    have hS : (D+1)*m+2*m≤T*m := by
      rw [←Nat.add_mul]
      exact Nat.mul_le_mul_right m hDT
    have hcostE : N*(2*N)+N*N=3*(N*N) := by ring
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

#print axioms variable_balanced_grid_of_roster1059
end RectangularH3.Backwards107
