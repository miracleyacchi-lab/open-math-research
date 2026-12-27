import U4OriginalCut100PhysicalDec27
import FC16OriginalSharpAFromSameCachedPolynomialInequalityDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000

lemma heightRatio {a b c t m r D p q : ℕ} (ha : 25≤a) (hb : 0<b)
    (hc : a+b-2+t=c) (_ht : 14≤t) (hr : expected a b c=r)
    (hm : r/a=m) (hd : 2*m=b+D) (dp : 0<D)
    (_hp : 1≤p) (pu : p≤8) (ratio : p*b≤q*(a+b-2+c)) :
    p*D≤q*t := by
  let W := a+b-2+c
  have wt : W+t=2*c := by unfold W;omega
  have rk := (native_rank_slack_738 a b c (by omega) hb).2
  rw [hr] at rk
  change r*W<a*b*c+W at rk
  have lower : a*m≤r := hm ▸ Nat.mul_div_le r a
  have l : a*D≥2 := by have := Nat.mul_le_mul_left a dp;omega
  have cost : (a*D-2)*W<a*b*t := by
    have x := congrArg (fun z:ℕ=>a*z*W) hd
    have y := congrArg (fun z:ℕ=>a*b*z) wt
    nlinarith only [x,y,rk,Nat.mul_le_mul_right W lower,
      congrArg (fun z:ℕ=>z*W) (Nat.sub_add_cancel l)]
  by_contra! h
  have v : a*b*t*q < (a*D-2)*W*q := by
    have u := Nat.mul_le_mul_left a (show q*t+1 ≤ p*D by omega)
    have pay : a*t*q < (a*D-2)*p := by
      nlinarith only [u,ha,pu,congrArg (fun z : ℕ => z*p) (Nat.sub_add_cancel l)]
    change p*b≤q*W at ratio
    nlinarith only [Nat.mul_lt_mul_of_pos_right pay hb,Nat.mul_le_mul_left (a*D-2) ratio]
  exact (not_le_of_gt v) (Nat.mul_le_mul_right _ cost.le)

lemma seats2 {a b t m D K : ℕ} (_ha : 25≤a) (bw : 2*a≤b) (hb : 100≤b)
    (ht : 14≤t) (lo : 3*a≤b ∨ 20≤t)
    (hd : 2*m=b+D) (kd : K=b-(m+1)) (du : D<14)
    (p : 5*D≤2*t) (q : b<3*a → 8*D≤3*t) :
    (D+2)*a≤b+D+K*(t-D-4) := by
  by_cases w : 3*a≤b
  · have e := Nat.mul_le_mul (show 5*a≤4*K by omega)
      (show 4*(D-1)≤5*(t-D-4) by omega)
    have l : D=0 ∨ (D-1)+1=D := by omega
    rcases l with l|l
    · rw [l];omega
    nlinarith only [e,w,congrArg (fun z:ℕ=>z*a) l,Nat.zero_le D]
  have u := q (by omega)
  have e := Nat.mul_le_mul (show 5*a≤6*K by omega)
    (show 6*D≤5*(t-D-4) by rcases (show D≤7 ∨ D=8 ∨ 9≤D by omega) with h|h|h <;> omega)
  nlinarith only [e,bw,Nat.zero_le D]
#print axioms heightRatio
#print axioms seats2
#check @sharpA13
#print axioms sharpA13
end RectangularH3.V24Central
