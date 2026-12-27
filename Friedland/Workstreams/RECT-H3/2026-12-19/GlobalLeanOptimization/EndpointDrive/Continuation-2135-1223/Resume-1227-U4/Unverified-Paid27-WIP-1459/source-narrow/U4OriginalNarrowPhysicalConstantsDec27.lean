import FC16OriginalV24FrameGridMathematicalBodyDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
noncomputable section
variable {a b c : ℕ}

theorem physicalConstantsN {a b c : ℕ} (ha : 25≤a) (wide : 3*a≤b ∧ 120≤b ∧ b<16*a ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13))
    (lo : L a b+5≤c) (cap : c≤L a b+27) :
    Data738 a b c (expected a b c) (expected a b c*(L a b+c)-a*b*c) := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let sig := r*(a+b-2+c)-a*b*c
  let l := a+(t-4)/2
  let n := (m-3)/16
  let S := b/6
  have hb : 120≤b := by omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have tl : 5≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hr : expected a b c = r := rfl
  have hs : sig = r*(a+b-2+c)-a*b*c := rfl
  have hm : r/a=m := rfl
  have ap : 0<a := by omega
  let W := a+b-2+c
  have wp : 0<W := by unfold W;omega
  have wt : W+t=2*c := by unfold W;omega
  obtain ⟨bot,top⟩ := native_rank_slack_738 a b c (by omega) (by omega)
  rw [hr] at bot top
  change a*b*c≤r*W at bot
  change r*W<a*b*c+W at top
  have many : 2*W≤b*t := by
    by_cases s : t=5
    · rw [s]; unfold W L at *;omega
    have v:=Nat.mul_le_mul_left (t-6) (show 12≤b by omega)
    have k:=congrArg (fun z:ℕ=>b*z) (Nat.sub_add_cancel (show 6≤t by omega))
    rw [Nat.mul_comm (t-6) b,Nat.mul_comm (t-6) 12] at v
    unfold W
    simp only [Nat.mul_add] at k
    omega
  have de : b+2 ≤ 2*r/a := by
    rw [Nat.le_div_iff_mul_le ap]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [bot,Nat.mul_le_mul_left a many,congrArg (fun z:ℕ=>a*b*z) wt]
  have upper : 4*r < a*(2*b+t) := by
    have h : a*(2*b+t)*W = 4*(a*b*c)+a*t*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) wt,congrArg (fun z:ℕ=>a*t*z) w]
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    have e : 4*W ≤ a*t*(2*a+t-4) := by
      have u:=Nat.mul_le_mul (Nat.mul_le_mul_left a tl) (show 2*a ≤ 2*a+t-4 by omega)
      have v:=Nat.mul_le_mul_left a ha
      unfold W
      nlinarith only [u,v,tu,ha,wide.2.2.1,show c=a+b-2+t from hc.symm,
        show 2*a+t-4+4=2*a+t by omega,show a+b-2+2=a+b by omega]
    nlinarith only [h,top,e]
  have u : 2*(2*r/a)<2*b+t := by
    by_contra! h
    have v := Nat.mul_le_mul_left a (show 2*b+t≤2*(2*r/a) by omega)
    nlinarith only [v,upper,ha,Nat.div_mul_le_self (2*r) a]
  have v := Nat.div_add_mod r a
  have vr := Nat.mod_lt r ap
  have dm : 2*m ≤ 2*r/a ∧ 2*r/a ≤ 2*m+1 := by
    unfold m
    constructor
    · rw [Nat.le_div_iff_mul_le ap]
      nlinarith only [Nat.div_mul_le_self r a]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ap]
      nlinarith only [v,vr]
  have hd : 2*m=b+D := by unfold D;omega
  have pos : 1≤D := by omega
  have du : 2*D≤t := by omega
  have up : 2*r/a+3≤b+t := by omega
  have hS : sig/a+1≤S := by
    have h : sig<W := by unfold sig; change r*W-a*b*c<W;omega
    have e := Nat.mul_le_mul_left (sig/a) ha
    have := Nat.div_mul_le_self sig a
    unfold S W at *
    omega
  have n3 : 3≤n := by unfold n;omega
  have nl : m+1≤n*l := by
    have u := Nat.mul_le_mul_left n ha
    have aa : a≤l := by unfold l;omega
    have bb := Nat.mul_le_mul_left n aa
    unfold n at *
    omega
  have plen : n*(D+3)+3≤m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *
    omega
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have cell : r-b-D≤(b-(m+1))*l := by
    let u:=(t-4)/2
    have k1 : 4*(b-(m+1))≥5*a := by omega
    have k2 : (2*t+3)*a ≤ 4*b+4*(b-(m+1))*u := by
      by_cases f : t=5
      · have b0:4*a+2≤b:=by unfold t at f;omega
        rw [f];omega
      have k3 := Nat.mul_le_mul_right a (show 2*t+3 ≤ 12+5*u by unfold u;omega)
      have k4 := Nat.mul_le_mul_right u k1
      nlinarith only [k3,k4,wide.1]
    have x := Nat.mul_le_mul_left a (show 4*m+4≤2*b+t+3 by omega)
    have y := congrArg (fun z:ℕ=>z*a) (Nat.sub_add_cancel (show m+1≤b by omega))
    change r-b-D≤(b-(m+1))*(a+u)
    have ma:=Nat.mul_le_mul_left m ha
    nlinarith only [x,y,k2,upper,show r-b-D+b+D≤r by omega]
  have cash : 4*(m+1)+15*(a+30)+S+b+D+2≤r := by
    have u := Nat.mul_le_mul_left m ha
    have fa := Nat.mul_le_mul_left a (show 60≤m by omega)
    have fm := Nat.mul_le_mul_left (m-60) ha
    have eq := congrArg (fun z:ℕ=>z*a) (Nat.sub_add_cancel (show 60≤m by omega))
    rw [Nat.add_mul, Nat.mul_comm 60] at eq
    unfold S
    omega
  have loD : D<14 := by omega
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
  have deg (i : Fin a) : d i+2≤t := by
    have h := (balanced_owner_pair_bounds100 (R:=r) pa i).2
    unfold d thirdDegree100
    omega
  have deep (i : Fin a) : l≤c-b-d i := by
    have := (balanced_owner_pair_bounds100 (R:=r) pa i).2
    unfold d thirdDegree100 l
    omega
  have ce (i : Fin a) : r-b-d i ≤ (b-M (N i))*(c-b-d i) := by
    have := dd i
    have := deg i
    have := deep i
    have := mb (N i)
    exact le_trans (by omega : r-b-d i ≤ r-b-D)
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  obtain ⟨base,bd,_,fl⟩ := fluxExact (A:=2*b+t+a) (by omega) (show 0<b by omega) hc hr hs
    (by omega) (by omega) (sharpA13 (by omega)) (by omega) (by omega)
  have flow (i : Fin a) : base i+nativeZtoTwoU6 a b c r sig i =
      base (N.symm i)+nativeSupplyU6 a b r i := by
    have paid := ce (N i)
    have f : M i*d i+base (N.symm i)+(r-b-d (N i)) =
        (b-M (N (N i)))*(c-b-d (N i))+base i+sg (N (N i)) := fl i
    change base i+((b-M (N (N i)))*(c-b-d (N i))-(r-b-d (N i))+sg (N (N i))) = base (N.symm i)+M i*d i
    omega

  have two (i : Fin a) : 2≤d i := by
    have := (balanced_owner_pair_bounds100 (R:=r) pa i).1
    unfold d thirdDegree100
    omega
  refine ⟨hs,pos,loD,fun i => ⟨two i, (dd i).2.trans (by omega), mb i⟩, ⟨base,bd,flow⟩, ?_⟩
  intro i g
  have mi := mb i
  have di := dd i
  have dg := dd (N.symm g)
  have el := deg (N.symm g)
  have s := sb g
  have lowN : n ≤ (M i - 3)/(d i+1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_le_mul_left n (show d i+1 ≤ D+3 by omega)
    omega
  have ck := ce (N.symm g)
  rw [N.apply_symm_apply] at ck
  have nn := nl.trans (Nat.mul_le_mul lowN (deep (N.symm g)))
  refine ⟨⟨n3.trans lowN,mi.2.trans nn⟩,?_,ck,?_⟩
  · change a≤c-b-d (N.symm g) ∧ c-b-d (N.symm g)≤a+30
    omega
  · change 4*(m+1)+15*(a+30)+sg g ≤ r-b-d (N.symm g)
    omega

#print axioms physicalConstantsN
end
end RectangularH3.V24Central
