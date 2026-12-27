import U5Low192Low28TwoSourceSameDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
noncomputable section
variable {a b c : ℕ}

/-- The second alternative, with the two actual donor blocks of §7.38. -/
def pairScope28 : Scope := fun a b c =>
  let r:=expected a b c
  let m:=r/a
  let d:=2*r/a-b
  let k:=cap28 a b c
  let sig:=r*(L a b+c)-a*b*c
  13≤a ∧ 65≤b ∧ L a b+5≤c ∧ 2*m-b<14 ∧
  2≤d ∧ k≤15 ∧ 3*k+2≤m ∧ 3*k+1≤c-b ∧
  2*b+(c-L a b)+a≤m*d ∧
  r-b-d≤(b-(m+1))*(c-b-k) ∧
  2*(m+1)+(c-b-d-1)*15+(sig/a+1)≤r-b-k

theorem pairGrid28 (ok : pairScope28 a b c) :
    GridSpan a b c (expected a b c) := by
  let t:=c-L a b
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let m:=r/a
  let d0:=2*r/a-b
  let k:=cap28 a b c
  obtain ⟨ha,hb,lo,sm,h0,hk,hm,hw,hf,cell,cash⟩:=ok
  change 2≤d0 at h0
  change k≤15 at hk
  change 3*k+2≤m at hm
  change 3*k+1≤c-b at hw
  change 2*b+t+a≤m*d0 at hf
  change r-b-d0≤(b-(m+1))*(c-b-k) at cell
  change 2*(m+1)+(c-b-d0-1)*15+(sig/a+1)≤r-b-k at cash
  have ap : 0<a := by omega
  let _ : NeZero a:=⟨by omega⟩
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let sg:=balancedOwner100 a sig
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have mb (i : Fin a) : m≤M i ∧ M i≤m+1 := balanced_owner_bounds100 (R:=r) ap i
  have sb (i : Fin a) : sg i ≤ sig/a+1 := (balanced_owner_bounds100 (R:=sig) ap i).2
  have price (i : Fin a) : d0≤d i ∧ d i≤k := by
    have := balanced_owner_pair_bounds100 (R:=r) ap i
    change d0≤d i ∧ d i≤2*r/a+1-b
    unfold d thirdDegree100 d0
    omega
  have eq : 2*r/a=b+d0 ∧ k=d0+1 := by
    change _ ∧ 2*r/a+1-b=d0+1
    unfold d0 at *
    omega
  have bot : 2*m≤2*r/a := by
    rw [Nat.le_div_iff_mul_le ap]
    unfold m
    nlinarith only [Nat.div_mul_le_self r a]
  have top : 2*r/a≤2*m+1 := by
    by_contra! bad
    have u:=Nat.mul_le_mul_right a (show 2*m+2≤2*r/a by omega)
    have y : r<(m+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self _)
    nlinarith only [u,y,Nat.div_mul_le_self (2*r) a]
  have ce (i : Fin a) : r-b-d i≤(b-M (N i))*(c-b-d i) := by
    have := price i
    have := mb (N i)
    exact le_trans (by omega : r-b-d i ≤ r-b-d0)
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  have hr : 13*m≤r := by
    have u:=Nat.mul_le_mul_left m ha
    exact le_trans (by rw [Nat.mul_comm 13];exact u) (Nat.div_mul_le_self r a)
  obtain ⟨base,bd,_,fl⟩ := fluxExact (A:=2*b+t+a) (r:=r) (sig:=sig) ha
    (by omega : 0<b) hc rfl rfl (by omega) (by omega) (sharpA13Copy ha) (by omega) (by omega)
  have flow (i : Fin a) : base i+nativeZtoTwoU6 a b c r sig i =
      base (N.symm i)+nativeSupplyU6 a b r i := by
    have := ce (N i)
    have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
    change base i+((b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i))) =
      base (N.symm i)+M i*d i
    omega
  have unit (i : Fin a) : m*d0≤nativeSupplyU6 a b r i := Nat.mul_le_mul (mb i).1 (price i).1
  have fits (i : Fin a) : base i≤nativeSupplyU6 a b r i := (bd i).trans (hf.trans (unit i))
  have pair:=two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply (nativeSupplyU6 a b r) (nativeZtoTwoU6 a b c r sig) base flow fits
  have e : L a b+t=c := hc
  have chair : u5OriginalRealTwoPacketSeatsDec26 a b t := by
    unfold u5OriginalRealTwoPacketSeatsDec26
    dsimp only
    rw [e]
    intro i
    have := price i
    have := price (N.symm (N (N i)))
    have := price (N.symm (N (N (N i))))
    change 2*d i+1≤c-b-d (N.symm (N (N i))) ∧ 2*d i+1≤c-b-d (N.symm (N (N (N i))))
    omega
  have core : Two28.Core a b t := by
    unfold Two28.Core
    dsimp only
    rw [e]
    refine ⟨show 0<2*m-b by omega,sm,pair,?_⟩
    intro g
    have := mb g
    have := price g
    have := price (N.symm g)
    have ck:=ce (N.symm g)
    rw [N.apply_symm_apply] at ck
    have := sb g
    exact ⟨show 3*d g+2≤M g by omega,show 1≤c-b-d (N.symm g) by omega,ck,
      show 2*(m+1)+(c-b-d (N.symm g)-1)*15+sg g≤r-b-d (N.symm g) by omega⟩
  have paid := Two28.grid ha hb chair core
  change GridSpan a b (L a b+t) (expected a b (L a b+t)) at paid
  rwa [e] at paid

#print axioms pairGrid28
end
end RectangularH3.V24Central
