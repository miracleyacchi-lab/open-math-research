import U4Seats100OriginalPhysicalGridDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.V24Central
set_option maxHeartbeats 2500000

/-- V.6, second test. Here one preceding owner suffices for the interval bound,
so only the first two of the four allowed destinations are needed. -/
def Cut100 (a b c r t m D sig A S n l : ℕ) : Prop :=
  13≤a ∧ 100≤b ∧ a+b-2+t=c ∧ r/a=m ∧ 2*m=b+D ∧
  sig=r*(a+b-2+c)-a*b*c ∧ sig/a+1 ≤ S ∧
  (a-1)*(2*b+t+a-4)+4*a < a*(A+1) ∧
  0<D ∧ D<14 ∧ (A≤m*D ∨ (∃ q, A≤q*m ∧ b+q≤2*r/a)) ∧ l+D+2+b=c ∧
  a≤l ∧ l+2≤a+30 ∧ 2*(D+2)+1≤l ∧
  3≤n ∧ n*(D+3)+3≤m ∧ m+1≤n*l ∧
  r-b-D≤(b-(m+1))*l ∧
  4*(m+1)+15*(a+30)+S+b+D+2≤r

theorem gridCut100 {a b c r t m D sig A S n l : ℕ}
    (hr : expected a b c = r) (cert : Cut100 a b c r t m D sig A S n l) :
    GridSpan a b c r := by
  obtain ⟨ha,hb,hc,hm,hd,hs,hS,hA,pos,lo,cut,el,la,ul,seats,n3,plen,nl,cell,cash⟩ := cert
  let _ : NeZero a := ⟨by omega⟩
  have pa : 0<a := by omega
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sg := balancedOwner100 a sig
  have mb (i : Fin a) : m ≤ M i ∧ M i ≤ m+1 := hm ▸ balanced_owner_bounds100 (R:=r) pa i
  have sb (i : Fin a) : sg i ≤ S := (balanced_owner_bounds100 (R:=sig) pa i).2.trans hS
  have dd (i : Fin a) : D ≤ d i ∧ d i ≤ D+2 := by
    change D ≤ M i + M (N i) - b ∧ M i + M (N i) - b ≤ D+2
    have := mb i
    have := mb (N i)
    omega
  have ce (i : Fin a) : r-b-d i ≤ (b-M (N i))*(c-b-d i) := by
    have := dd i
    have := mb (N i)
    exact le_trans (by omega : r-b-d i ≤ r-b-D)
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  obtain ⟨base,bd,fl⟩ := fluxBox (A:=A) ha (show 0<b by omega) hc hr hs
    (by omega) (by omega) hA (by omega) (by omega)
  have flow (i : Fin a) : base i+nativeZtoTwoU6 a b c r sig i =
      base (N.symm i)+nativeSupplyU6 a b r i := by
    have paid := ce (N i)
    have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
    change base i+((b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i))) = base (N.symm i)+M i*d i
    omega
  have fits (i : Fin a) : base i ≤ nativeSupplyU6 a b r i := by
    rcases cut with one|⟨q,ab,dh⟩
    · exact (bd i).trans (one.trans (Nat.mul_le_mul (mb i).1 (dd i).1))
    have x := (balanced_owner_pair_bounds100 (R:=r) pa i).1
    have price : q≤d i := by unfold d thirdDegree100;omega
    rw [Nat.mul_comm] at ab
    exact (bd i).trans (ab.trans (Nat.mul_le_mul (mb i).1 price))
  have pair := two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply (nativeSupplyU6 a b r) (nativeZtoTwoU6 a b c r sig) base flow fits
  have eq : L a b+t = c := hc
  have sl : r*(L a b+c)-a*b*c=sig := hs.symm
  have ds : 2*m-b=D := by omega
  have chair : u5OriginalRealTwoPacketSeatsDec26 a b t := by
    unfold u5OriginalRealTwoPacketSeatsDec26
    dsimp only
    rw [eq,hr]
    intro i
    have h := dd i
    have y := dd (N.symm (N (N i)))
    have z := dd (N.symm (N (N (N i))))
    change 2*d i+1 ≤ c-b-d (N.symm (N (N i))) ∧ 2*d i+1 ≤ c-b-d (N.symm (N (N (N i))))
    omega
  have core : U5PositiveLowPhysicalCoreDec26 a b t := by
    unfold U5PositiveLowPhysicalCoreDec26
    dsimp only
    rw [hc,hr,hm,ds,←hs]
    refine ⟨pos,lo,pair,?_⟩
    intro i g
    have mi := mb i
    have di := dd i
    have dg := dd (N.symm g)
    have s := sb g
    have lowN : n ≤ (M i - 3)/(d i+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := Nat.mul_le_mul_left n (show d i+1 ≤ D+3 by omega)
      omega
    have ck := ce (N.symm g)
    rw [N.apply_symm_apply] at ck
    have nn := nl.trans (Nat.mul_le_mul lowN (show l≤c-b-d (N.symm g) by omega))
    refine ⟨⟨n3.trans lowN,mi.2.trans nn⟩,?_,ck,?_⟩
    · change a≤c-b-d (N.symm g) ∧ c-b-d (N.symm g)≤a+30
      omega
    · change 4*(m+1)+15*(a+30)+sg g ≤ r-b-d (N.symm g)
      omega
  have out := Seats100.grid
      (by omega : 13 ≤ a) hb chair core
  change GridSpan a b (L a b+t) (expected a b (L a b+t)) at out
  rwa [eq,hr] at out
#check @gridCut100
#print axioms gridCut100
end RectangularH3.V24Central
