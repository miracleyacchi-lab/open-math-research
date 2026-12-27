import U4Seats100OriginalPhysicalGridDec27
import FC16OriginalV24FrameGridMathematicalBodyDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- Consume the original h'=2 geometry whenever it fits. -/
theorem gridFromTwo100 {a b c : ℕ} (ha : 25≤a) (wide : 4*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) (two : twoAt a b c) :
    GridSpan a b c (expected a b c) := by
  have e : L a b+(c-L a b)=c := by omega
  obtain ⟨_,pos,sm,_,_,cost⟩ := baseData4 ha wide lo cap
  have seat := u5_both_actual_receiver_seats_from_true_half_offset_only_dec26 a b (c-L a b)
    (by omega) (by omega) (by omega)
  have core : U5PositiveLowPhysicalCoreDec26 a b (c-L a b) := by
    unfold U5PositiveLowPhysicalCoreDec26
    dsimp only
    rw [show a+b-2+(c-L a b)=c from e]
    exact ⟨pos,sm,two,cost⟩
  have out := Seats100.grid
      (by omega : 13 ≤ a) (by omega : 100 ≤ b) seat core
  change GridSpan a b (L a b+(c-L a b)) (expected a b (L a b+(c-L a b))) at out
  rwa [e] at out

theorem mid4 {a b c : ℕ} (ha : 25≤a) (wide : 4*a≤b)
    (lo : L a b+13≤c) (cap : c≤L a b+27) : GridSpan a b c (expected a b c) := by
  let r:=expected a b c
  let m:=r/a
  let W:=a+b-2+c
  let t:=c-L a b
  let N:=finRotate a
  have tl : 13≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have wt : W+t=2*c := by unfold W;omega
  have wp : 0<W := by unfold W;omega
  obtain ⟨bot,_⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  change a*b*c≤r*W at bot
  have many : 5*W≤b*t := by
    have v := Nat.mul_le_mul_right (t-13) (show 5≤b by omega)
    have z := congrArg (fun x:ℕ=>b*x) (Nat.sub_add_cancel tl)
    rw [Nat.mul_add] at z
    unfold W
    omega
  have de : b+5 ≤ 2*r/a := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [bot,Nat.mul_le_mul_left a many,congrArg (fun z:ℕ=>a*b*z) wt]
  have lo5 : L a b+5≤c := by omega
  obtain ⟨_,pos,_,pts,⟨F,bd,h⟩,_⟩ := baseData4 ha wide lo5 cap
  change 1≤2*m-b at pos
  have fits (i : Fin a) : F i ≤ nativeSupplyU6 a b r i := by
    have d : 5 ≤ thirdDegree100 a b r i := by
      have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).1
      unfold thirdDegree100
      omega
    have strength : 4≤2*m-b := by
      have u := (Nat.le_div_iff_mul_le (show 0<a by omega)).mp de
      have v : r<(m+1)*a := (Nat.div_lt_iff_lt_mul (show 0<a by omega)).mp (Nat.lt_succ_self _)
      by_contra! h
      have p := Nat.mul_le_mul_right a (show 2*m+2≤b+5 by omega)
      nlinarith only [u,v,p]
    have bm := (pts i).2.2.1
    have z : 2*b+t+a≤m*5 := by omega
    exact (bd i).trans (z.trans (Nat.mul_le_mul bm d))
  exact gridFromTwo100 ha wide lo5 cap (two_receivers_from_single_residual738 N N.symm N.apply_symm_apply
    N.symm_apply_apply _ _ F h fits)
#print axioms gridFromTwo100
#print axioms mid4
end RectangularH3.V24Central
