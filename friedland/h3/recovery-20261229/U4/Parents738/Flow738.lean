import Parents738
import Sums737

/- V24Four.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2000000

/-- The index i in Z refers to receiver i+2.  Rows are split into the
four original destinations i+2,i+3,i+4,i+5 from §7.84. -/
def FourFlow {ι : Type*} (N : Equiv.Perm ι) (S Z : ι → ℕ) : Prop :=
  ∃ A B C D : ι → ℕ, (∀ i, A i + B i + C i + D i = S i) ∧
    ∀ i, A i + B (N.symm i) + C (N.symm (N.symm i)) +
        D (N.symm (N.symm (N.symm i))) = Z i

/-- Three outstanding supplies suffice for an integral four-column flow.
The newest marks remain in the queue. No enumeration or matching oracle. -/
theorem four_of_balance {ι : Type*} (N : Equiv.Perm ι) (S Z F : ι → ℕ)
    (h : ∀ i, F i + Z i = F (N.symm i) + S i)
    (cap : ∀ i, F i ≤ S i + S (N.symm i) + S (N.symm (N.symm i))) :
    FourFlow N S Z := by
  let x (i : ι) := min (F i) (S i)
  let y (i : ι) := min (F i - S i) (S (N.symm i))
  let z (i : ι) := F i - S i - S (N.symm i)
  have split (i : ι) : F i = x i + y i + z i := by unfold x y z;omega
  have xx (i : ι) : x i ≤ S i := min_le_right _ _
  have yy (i : ι) : y i ≤ x (N.symm i) := by
    have := h i
    unfold x y
    omega
  have zz (i : ι) : z i ≤ y (N.symm i) := by
    have := h i
    have := cap i
    unfold y z
    omega
  refine ⟨fun i => S i - x i, fun i => x i - y (N i),
    fun i => y (N i) - z (N (N i)), fun i => z (N (N i)), ?_, ?_⟩
  · intro i
    have u := yy (N i)
    have v := zz (N (N i))
    rw [N.symm_apply_apply] at u v
    have := xx i
    dsimp only
    omega
  intro i
  simp only [Equiv.apply_symm_apply]
  have := xx i
  have := yy i
  have := zz i
  have := h i
  have := split i
  have := split (N.symm i)
  omega
#print axioms four_of_balance
end RectangularH3.V24Central

end

/- V24FourData.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 2400000

/-- The same physical column counts, the same shifted demand and the same
slack as in V24 Lemma 7.38. The last inequality is a uniform majorant
of the receiver price. The incoming marks are bounded by 4*(m+1). -/
theorem sharpA13Copy {a b t : ℕ} (ha : 13≤a) :
    (a-1)*(2*b+t+a-4)+4*a < a*(2*b+t+a+1) := by
  have id : (a-1)*(2*b+t+a-4)+(2*b+t+a-4)=a*(2*b+t+a-4) := by
    rw [←Nat.succ_mul,show (a-1).succ=a by omega]
  have eq := congrArg (fun x:ℕ => a*x) (show 2*b+t+a+1=(2*b+t+a-4)+5 by omega)
  rw [Nat.mul_add _ _ 5] at eq
  omega

def Data738 (a b c r sig : ℕ) : Prop :=
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sg := balancedOwner100 a sig
  let m := r/a
  sig=r*(L a b+c)-a*b*c ∧ 1≤2*m-b ∧ 2*m-b<14 ∧
  (∀ i, 2≤d i ∧ d i≤15 ∧ m≤M i ∧ M i≤m+1) ∧
  (∃ F : Fin a → ℕ, (∀ i, F i≤2*b+(c-L a b)+a) ∧
    ∀ i, F i+nativeZtoTwoU6 a b c r sig i=F (N.symm i)+nativeSupplyU6 a b r i) ∧
  ∀ i g, let dp:=d (N.symm g)
         let n:=(M i-3)/(d i+1)
         let ell:=c-b-dp
         let K:=b-M g
         let cells:=r-b-dp
         (3≤n ∧ M i≤n*ell) ∧ (a≤ell ∧ ell≤a+30) ∧ cells≤K*ell ∧
          4*(m+1)+15*(a+30)+sg g≤cells

theorem physicalConstants {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) :
    Data738 a b c (expected a b c) (expected a b c*(L a b+c)-a*b*c) := by
  let t := c-L a b
  let r := expected a b c
  let m := r/a
  let D := 2*m-b
  let sig := r*(a+b-2+c)-a*b*c
  let l := a
  let n := (m-3)/16
  let S := b/6
  have hb : 400≤b := by omega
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
    have v:=Nat.mul_le_mul_left b tl
    unfold W
    omega
  have de : b+2 ≤ 2*r/a := by
    rw [Nat.le_div_iff_mul_le ap]
    apply Nat.le_of_mul_le_mul_right _ wp
    nlinarith only [bot,Nat.mul_le_mul_left a many,congrArg (fun z:ℕ=>a*b*z) wt]
  have upper : 4*r < a*(2*b+t)+4 := by
    have h : a*(2*b+t)*W = 4*(a*b*c)+a*t*(2*a+t-4) := by
      have w : W=2*b+(2*a+t-4) := by unfold W;omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) wt,congrArg (fun z:ℕ=>a*t*z) w]
    apply Nat.lt_of_mul_lt_mul_right (a:=W)
    nlinarith only [h,top,Nat.zero_le (a*t*(2*a+t-4))]
  have u : 2*(2*r/a)≤2*b+t := by
    by_contra! h
    have v := Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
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
    unfold l n at *
    omega
  have plen : n*(D+3)+3≤m := by
    have u := Nat.mul_le_mul_left n (show D+3≤16 by omega)
    unfold n at *
    omega
  have ml : m*a ≤ r := Nat.div_mul_le_self r a
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (Nat.lt_succ_self _)
  have cell : r-b-D≤(b-(m+1))*l := by
    have z := Nat.mul_le_mul_left a (show m≤b-(m+1)+14 by omega)
    unfold l
    have u := Nat.mul_le_mul_left m ha
    nlinarith only [mh,z,wide,ha,Nat.zero_le D,Nat.zero_le ((b-(m+1))*a),
      show r-b-D+b+D≤r by omega]
  have cash : 4*(m+1)+15*(a+30)+S+b+D+2≤r := by
    have u := Nat.mul_le_mul_left m ha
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
  have ce (i : Fin a) : r-b-d i ≤ (b-M (N i))*(c-b-d i) := by
    have := dd i
    have := deg i
    unfold l at cell
    have := mb (N i)
    exact le_trans (by omega : r-b-d i ≤ r-b-D)
      (cell.trans (Nat.mul_le_mul (by omega) (by omega)))
  obtain ⟨base,bd,_,fl⟩ := fluxExact (A:=2*b+t+a) (by omega) (show 0<b by omega) hc hr hs
    (by omega) (by omega) (sharpA13Copy (by omega)) (by omega) (by omega)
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
  have nn := nl.trans (Nat.mul_le_mul lowN (show l≤c-b-d (N.symm g) by omega))
  refine ⟨⟨n3.trans lowN,mi.2.trans nn⟩,?_,ck,?_⟩
  · change a≤c-b-d (N.symm g) ∧ c-b-d (N.symm g)≤a+30
    omega
  · change 4*(m+1)+15*(a+30)+sg g ≤ r-b-d (N.symm g)
    omega
#print axioms physicalConstants
end RectangularH3.V24Central

end

/- V24FourFlow.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def fourAt (a b c : ℕ) : Prop :=
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  FourFlow (finRotate a) (nativeSupplyU6 a b r) (nativeZtoTwoU6 a b c r sig)

def twoAt (a b c : ℕ) : Prop :=
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  ∃ A B : Fin a → ℕ, (∀ i, A i+B i=nativeSupplyU6 a b r i) ∧
    ∀ i, A i+B ((finRotate a).symm i)=nativeZtoTwoU6 a b c r sig i

/-- V24 §8.78 at h'=4, s=2: actual integers satisfying all row and
column equations for a single configuration. -/
theorem paperFour {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : fourAt a b c := by
  let r := expected a b c
  let m := r/a
  let N := finRotate a
  obtain ⟨_,pos,_,pts,⟨F,bd,h⟩,_⟩ := physicalConstants ha wide lo cap
  change 1≤2*m-b at pos
  have unit (i : Fin a) : 2*m ≤ nativeSupplyU6 a b (expected a b c) i :=
    Nat.mul_comm 2 m ▸ Nat.mul_le_mul (pts i).2.2.1 (pts i).1
  refine four_of_balance N _ _ F h ?_
  intro i
  exact (bd i).trans (by have := unit i;have := unit (N.symm i);have := unit (N.symm (N.symm i));omega)

/-- With the physical mass and the same slack, the old h'=2 specialization
cannot be used even by changing all split coefficients. -/
theorem notTwo32 : ¬twoAt 32 1537 1573 := by
  let N := finRotate 32
  let S := nativeSupplyU6 32 1537 24639
  let Z := nativeZtoTwoU6 32 1537 1573 24639 28
  have miss : S 29 + S 30 + S 31 + S 0 < Z 30 + Z 31 + Z 0 := by decide +kernel
  rintro ⟨A,B,h,k⟩
  change ∀ i, A i+B i=S i at h
  change ∀ i, A i+B (N.symm i)=Z i at k
  have e1 := k 30
  have e2 := k 31
  have e3 := k 0
  rw [show N.symm 30=29 by decide +kernel] at e1
  rw [show N.symm 31=30 by decide +kernel] at e2
  rw [show N.symm 0=31 by decide +kernel] at e3
  have := h 29
  have := h 30
  have := h 31
  have := h 0
  omega

theorem strictBreak32 : Strict 32 1537 1573 ∧ expected 32 1537 1573=24639 ∧
    ¬twoAt 32 1537 1573 ∧ fourAt 32 1537 1573 :=
  ⟨by constructor <;> decide, by decide, notTwo32, paperFour (by decide) (by decide) (by decide) (by decide)⟩

end RectangularH3.V24Central

end

/- V24Packets.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
open RectangularH3.Backwards107.U1AllOwner
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2200000

/-- Original whole groups and the 2d+1 special group from §7.34.
The last index counts the number of special groups. A split carries the
actual subset of degrees 1 through 2d used for its first destination. -/
inductive Bundles {ι : Type*} [DecidableEq ι] (d : ℕ) :
    ℕ → ℕ → (ι → ℕ) → Prop where
  | nil : Bundles d 0 0 (fun _ => 0)
  | whole {m n p : ℕ} {u v : ι → ℕ} (j : ι)
      (small : d+1≤p) (large : p≤2*d+1)
      (pay : ∀ k, v k=u k+(if k=j then d*p else 0))
      (prev : Bundles d m n u) : Bundles d (m+p) n v
  | special {m n z : ℕ} {u v : ι → ℕ} (i j : ι) (ne : i≠j)
      (size : z≤d*(2*d+1))
      (degrees : ∃ A : Finset ℕ, (∀ k∈A, 1≤k ∧ k≤2*d) ∧ ∑ k∈A,k=z)
      (pay : ∀ k, v k=u k+(if k=i then z else 0)+(if k=j then d*(2*d+1)-z else 0))
      (prev : Bundles d m n u) : Bundles d (m+(2*d+1)) (n+1) v

lemma specialDegrees {d z : ℕ} (size : z≤d*(2*d+1)) :
    ∃ A : Finset ℕ, (∀ k∈A, 1≤k ∧ k≤2*d) ∧ ∑ k∈A,k=z := by
  have cap : 2*z ≤ (2*d+1)*(2*d+1-1) := by
    rw [Nat.add_sub_cancel]
    nlinarith only [size]
  obtain ⟨A,h,s⟩ := subsum737 _ _ cap
  refine ⟨A.erase 0,?_,?_⟩
  · intro k t
    have y := Finset.mem_erase.mp t
    have := Finset.mem_range.mp (h y.2)
    omega
  have eq : ∑ k∈A.erase 0,k = ∑ k∈A,k := by
    by_cases p : 0∈A
    · simpa only [Nat.add_zero] using
        (Finset.sum_erase_add _ (fun x:ℕ=>x) p)
    rw [Finset.erase_eq_of_notMem p]
  omega

lemma atLeastAverage {ι : Type*} {s : Finset ι} {v : ι → ℕ} {q : ℕ}
    (ne : s.Nonempty) (h : s.card*q≤∑ k∈s,v k) : ∃ j∈s, q≤v j := by
  by_contra! bad
  have a := Finset.sum_lt_sum_of_nonempty ne (fun k hk => bad k hk)
  rw [Finset.sum_const,smul_eq_mul] at a
  omega

/-- With n+1 active receivers and n equal special groups, empty one receiver
each time. This is the minimum-demand step in Corollary 7.37. -/
theorem specialBundles {ι : Type*} [DecidableEq ι] (d : ℕ) (n : ℕ)
    (s : Finset ι) (v : ι→ℕ) (sz : s.card=n+1) (out : ∀ i, i∉s → v i=0)
    (sum : ∑ i∈s, v i=n*(d*(2*d+1))) :
    Bundles d (n*(2*d+1)) n v := by
  induction n generalizing s v with
  | zero =>
    rw [zero_mul] at sum ⊢
    have e : v=fun _=>0 := by
      funext i
      by_cases h : i∈s
      · have t := Finset.single_le_sum (f:=v) (fun j _=>Nat.zero_le _) h
        exact Nat.eq_zero_of_le_zero (t.trans sum.le)
      exact out i h
    rw [e]
    exact .nil
  | succ n ih =>
    let T:=d*(2*d+1)
    change ∑ i∈s,v i=(n+1)*T at sum
    have ne := Finset.card_pos.mp (show 0<s.card by omega)
    obtain ⟨i,hi,vi⟩ : ∃ i∈s, v i≤T := by
      by_contra! bad
      have e := Finset.sum_lt_sum_of_nonempty ne (fun k hk => bad k hk)
      rw [Finset.sum_const,smul_eq_mul,sz,Nat.succ_mul (n+1)] at e
      omega
    let r := s.erase i
    have cr : r.card=n+1 := by unfold r;rw [Finset.card_erase_of_mem hi];omega
    have sr : (∑ k∈r,v k)+v i=(n+1)*T := (Finset.sum_erase_add s v hi).trans sum
    have price : r.card*(T-v i) ≤ ∑ k∈r,v k := by
      rw [cr,Nat.mul_sub]
      have := Nat.mul_le_mul_right (v i) (show 1≤n+1 by omega)
      omega
    obtain ⟨j,hj,pj⟩ := atLeastAverage (Finset.card_pos.mp (by omega : 0<r.card)) price
    have ji := (Finset.mem_erase.mp hj).1
    let u := fun k=>if k=i then 0 else if k=j then v k-(T-v i) else v k
    have ux (k) (h : k∉r) : u k=0 := by
      by_cases e : k=i
      · simp [u,e]
      have ne : k≠j := by rintro rfl;contradiction
      have t : k∉s := fun m=>h (Finset.mem_erase.mpr ⟨e,m⟩)
      simp only [u,if_neg e,if_neg ne,out k t]
    have ue (k) : v k=u k+(if k=i then v i else 0)+(if k=j then T-v i else 0) := by
      by_cases e : k=i
      · subst k;simp [u,Ne.symm ji]
      by_cases f : k=j
      · subst k;simp [u,ji,Nat.sub_add_cancel pj]
      simp [u,e,f]
    have us : (∑ k∈r,v k)=(∑ k∈r,u k)+(T-v i) := by
      calc
        _ = ∑ k∈r,(u k+(if k=i then v i else 0)+(if k=j then T-v i else 0)) :=
          Finset.sum_congr rfl (fun k _=>ue k)
        _ = _ := by
          have ni : i∉r := Finset.notMem_erase _ _
          simp [Finset.sum_add_distrib,ni,hj]
    have ok : ∑ k∈r,u k=n*T := by rw [Nat.succ_mul] at sr;omega
    rw [Nat.succ_mul]
    exact .special i j (Ne.symm ji) vi (specialDegrees vi) ue (ih r u cr ux ok)
#print axioms specialBundles
end RectangularH3.V24Central

end

/- V24Assemble.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2500000

/-- Ordinary groups use between d+1 and 2d+1 points. Reserve precisely
h-1 long special groups. This version of 7.37 uses only the split sizes
available in the Lean proof of the packet lemma. -/
lemma anyBundles {ι : Type*} [DecidableEq ι] [Fintype ι] (d n : ℕ)
    (card : Fintype.card ι=n+1) (u : ℕ) (v : ι→ℕ)
    (big : u=0 ∨ d+1≤u)
    (mass : ∑ i,v i=d*(n*(2*d+1)+u)) :
    Bundles d (n*(2*d+1)+u) n v := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    rcases big with rfl|large
    · rw [Nat.add_zero] at mass ⊢
      exact specialBundles d n Finset.univ v (by simpa using card) (by simp)
        (by rw [mass];ring)
    let p := if u≤2*d+1 then u else d+1
    have lp : d+1≤p := by unfold p;split <;> omega
    have up : p≤2*d+1 := by unfold p;split <;> omega
    have le : p≤u := by unfold p;split <;> omega
    have rest : u-p=0 ∨ d+1≤u-p := by unfold p;split <;> omega
    have cost : (Finset.univ : Finset ι).card*(d*p)≤∑ i,v i := by
      rw [mass,Finset.card_univ,card]
      have h := Nat.add_le_add (Nat.mul_le_mul_left n up) le
      nlinarith only [Nat.mul_le_mul_left d h]
    have ne : (Finset.univ : Finset ι).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ,card];omega)
    obtain ⟨j,_,pay⟩ := atLeastAverage ne cost
    let f := fun k=>if k=j then v k-d*p else v k
    have bill (k) : v k=f k+(if k=j then d*p else 0) := by
      by_cases e : k=j
      · subst k;simp [f,Nat.sub_add_cancel pay]
      simp [f,e]
    have eq : (∑ i,v i)=(∑ i,f i)+d*p := by
      calc
        _ = ∑ i,(f i+(if i=j then d*p else 0)) := Finset.sum_congr rfl (fun i _ => bill i)
        _ = _ := by simp [Finset.sum_add_distrib]
    have m : ∑ i,f i=d*(n*(2*d+1)+(u-p)) := by
      have z := congrArg (fun x:ℕ=>d*(n*(2*d+1)+x)) (Nat.sub_add_cancel le)
      rw [←Nat.add_assoc,Nat.mul_add d _ p] at z
      omega
    have prev := ih (u-p) (by omega) f rest m
    have z := Bundles.whole j lp up bill prev
    rwa [Nat.add_assoc,Nat.sub_add_cancel le] at z

/-- Four physical destinations for each owner, with the SAME payments
in all receiver equations. The indices 0,1,2,3 mean shifts 2,3,4,5. -/
def Packet738 (a b c : ℕ) : Prop :=
  let r := expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let P:=(finRotate a).symm
  ∃ V : Fin a → Fin 4 → ℕ,
    (∀ i, Bundles (d i) (M i) 3 (V i)) ∧
    (∀ i, ∑ j,V i j=nativeSupplyU6 a b r i) ∧
    (∀ i, V i 0+V (P i) 1+V (P (P i)) 2+V (P (P (P i))) 3=nativeZtoTwoU6 a b c r sig i) ∧
    (∀ i g, 2*d i+1≤c-b-d (P g))

theorem allPackets {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Packet738 a b c := by
  let r := expected a b c
  let m := r/a
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let sig:=r*(L a b+c)-a*b*c
  obtain ⟨_,pm,_,pts,_,_⟩ := physicalConstants ha wide lo cap
  change 1≤2*m-b at pm
  obtain ⟨A,B,C,D,rows,cols⟩ := paperFour ha wide lo cap
  let V : Fin a→Fin 4→ℕ := fun i j=>if j=0 then A i else if j=1 then B i else if j=2 then C i else D i
  have eq (i) : ∑ j,V i j=nativeSupplyU6 a b r i := by
    rw [Fin.sum_univ_four]
    exact rows i
  refine ⟨V,?_,eq,?_,?_⟩
  · intro i
    let u:=M i-3*(2*d i+1)
    have bound : d i≤15 := (pts i).2.1
    have count : m≤M i := (pts i).2.2.1
    have ub : d i+1≤u := by unfold u;omega
    have sz : 3*(2*d i+1)+u=M i := by unfold u;omega
    have mass : ∑ j,V i j=d i*(3*(2*d i+1)+u) := by
      rw [eq,sz,Nat.mul_comm]
      rfl
    have w := anyBundles (d i) 3 (by decide : Fintype.card (Fin 4)=3+1) u (V i) (.inr ub) mass
    rw [sz] at w
    exact w
  · intro i
    exact cols i
  intro i g
  let t:=c-L a b
  have tl : 5≤t := by unfold t;omega
  have tu : t≤27 := by unfold t;omega
  have hc : a+b-2+t=c := by unfold t L at *;omega
  have up : 2*(2*r/a)≤2*b+t := by
    have e : a*(2*b+t)*(a+b-2+c)=4*(a*b*c)+a*t*(2*a+t-4) := by
      have l : a+b-2+c=2*b+(2*a+t-4) := by omega
      have p : 2*c=a+b-2+c+t := by omega
      nlinarith only [congrArg (fun z:ℕ=>a*b*z) p,congrArg (fun z:ℕ=>a*t*z) l]
    have top := (native_rank_slack_738 a b c (by omega) (by omega)).2
    have z : 4*r<a*(2*b+t)+4 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=a+b-2+c)
      unfold r
      nlinarith only [top,e,Nat.zero_le (a*t*(2*a+t-4))]
    by_contra! h
    have v := Nat.mul_le_mul_left a (show 2*b+t+1≤2*(2*r/a) by omega)
    nlinarith only [v,z,ha,Nat.div_mul_le_self (2*r) a]
  have dp : d (N.symm g)≤15 := (pts _).2.1
  have di : 2*d i≤t+2 := by
    have := (balanced_owner_pair_bounds100 (R:=r) (show 0<a by omega) i).2
    unfold d thirdDegree100
    omega
  change 2*d i+1≤c-b-d (N.symm g)
  omega
#print axioms anyBundles
#print axioms allPackets
end RectangularH3.V24Central

end

/- V24Seats.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2400000

/-- §7.81. Place the actual point labels. A slot is injective separately
on each entire group, and has room for the mark and every arm. -/
def Slots735 (e k : ℕ) {n : ℕ} (p : Fin n → ℕ) (arms : (i:Fin n) → Fin (p i) → ℕ) : Prop :=
  ∃ sl : (i:Fin n) → Fin (p i) ↪ Fin e,
    ∀ x, (∑ i, ∑ j, if sl i j=x then 1+arms i j else 0)≤k

theorem place735 {n e k : ℕ} (p : Fin n → ℕ) (arms : (i:Fin n) → Fin (p i) → ℕ)
    (seat : ∀ i, p i≤e) (lim : ∀ i j, arms i j≤15)
    (budget : (∑ i,p i)+(∑ i,∑ j,arms i j)+(e-1)*15≤k*e) :
    Slots735 e k p arms := by
  let pos (i : Fin n) : Fin (p i) ↪ Fin e := Fin.castLEEmb (seat i)
  let w := fun i=>Packet.packetMarkWeight1225 (pos i) (arms i)
  have mass := Packet.original_reserved_packet_total_counts_real_marks_and_transfer_arms1225 p pos arms
  rw [Fintype.card_sigma] at mass
  simp only [Fintype.card_fin] at mass
  have cap (i : Fin n) (u : Fin e) : w i u≤16 :=
    Packet.original_reserved_packet_weight_bound_from_its_own_arms1225 (pos i) (arms i)
      (fun j=>by have := lim i j;omega) u
  have cost : (∑ i,∑ j,w i j)+(e-1)*15≤k*e := by unfold w;rw [mass];exact budget
  obtain ⟨pi,paid⟩ := original_packet_placement_pays_every_row735 w (d:=15)
    (fun i u v=>by have := cap i u;omega) cost
  refine ⟨fun i=>(pos i).trans (pi i).symm.toEmbedding,?_⟩
  intro x
  have z := (Packet.original_inverse_packet_slots_really_count_those_marks_only1225 p pos arms pi x).1
  exact le_trans z.ge (paid x)

/-- The same shifted demand that the four-recipient flow attains is used
for all local placements. There is no free integer capacity parameter. -/
def OriginalSeats (a b c : ℕ) : Prop :=
  let r:=expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let N:=finRotate a
  let P:=N.symm
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  ∀ i, let g:=N (N i)
       let e:=c-b-d (P g)
       let k:=b-M g
       let cells:=r-b-d (P g)
       M (N i)≥k ∧
       (∀ (n : ℕ) (p:Fin n→ℕ) (arms:(j:Fin n)→Fin (p j)→ℕ),
        (∀ j,p j≤e) → (∀ j l,arms j l≤15) →
        (∑ j,p j)≤M i+M (P i)+M (P (P i))+M (P (P (P i))) →
        (∑ j,∑ l,arms j l)=nativeZtoTwoU6 a b c r sig i →
        k*e≤cells+(∑ j,∑ l,arms j l) ∧ Slots735 e k p arms)

theorem seatsOfData {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : OriginalSeats a b c := by
  let r:=expected a b c
  let m:=r/a
  let sig:=r*(L a b+c)-a*b*c
  let N:=finRotate a
  let P:=N.symm
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  obtain ⟨_,h,_,pts,_,data⟩ := physicalConstants ha wide lo cap
  change 1≤2*m-b at h
  have sizes (q : Fin a) : m≤M q ∧ M q≤m+1 := (pts q).2.2
  intro i
  let g:=N (N i)
  let e:=c-b-d (P g)
  let k:=b-M g
  let cells:=r-b-d (P g)
  let sg:=balancedOwner100 a sig g
  have a0 := sizes g
  have b0 := sizes (N i)
  refine ⟨show k≤M (N i) by unfold k;omega,?_⟩
  intro n p arms seat lim count amount
  have ds := data i g
  change _ ∧ (a≤e ∧ e≤a+30) ∧ cells≤k*e ∧ 4*(m+1)+15*(a+30)+sg≤cells at ds
  have hpg : P g=N i := N.symm_apply_apply _
  have exactZ : (∑ j,∑ l,arms j l)=k*e-cells+sg := by
    rw [amount]
    unfold e cells
    rw [hpg]
    rfl
  have bound : (∑ j,p j)≤4*(m+1) := by
    change (∑ j,p j)≤M i+M (P i)+M (P (P i))+M (P (P (P i))) at count
    have := sizes i
    have := sizes (P i)
    have := sizes (P (P i))
    have := sizes (P (P (P i)))
    omega
  refine ⟨show k*e≤cells+(∑ j,∑ l,arms j l) by omega,place735 (k:=k) (e:=e) p arms seat lim ?_⟩
  omega
#print axioms place735
#print axioms seatsOfData
end RectangularH3.V24Central

end

/- V24Actual.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2000000
noncomputable section

/-- The three split packets of an owner have separate directions.
The one shared side function of each packet controls both destinations. -/
inductive Piece (d : ℕ) where
  | full (p : ℕ) (lb : d+1≤p) (ub : p≤2*d+1) (dest : Fin 4)
  | split (i j : Fin 4) (ne : i≠j) (side : Fin d ⊕ Fin d → Bool)

structure MarkRow where
  size : ℕ
  arms : Fin size → ℕ

def MarkRow.total (w : MarkRow) : ℕ := ∑ j,w.arms j

def Piece.row {d : ℕ} (k : Fin 4) : Piece d → MarkRow
  | .full p _ _ i => ⟨p,fun _=>if k=i then d else 0⟩
  | .split i j _ side => ⟨2*d+1,fun x=>
      if k=i then actualSingleSplitPerMarkArms1225 side x else
      if k=j then actualSingleSplitPerMarkArms1225 (fun b=> !(side b)) x else 0⟩

def Piece.extra {d : ℕ} : Piece d → ℕ
  | .full .. => 0
  | .split .. => 1

lemma usedMarks {d : ℕ} (x : Piece d) (k : Fin 4) :
    d+1≤(x.row k).size ∧ (x.row k).size≤2*d+1 ∧
    ∀ j,(x.row k).arms j≤d := by
  cases x with
  | full p lb ub i =>
    refine ⟨lb,ub,?_⟩
    intro j
    simp only [Piece.row]
    split <;> omega
  | split i j ne side =>
    simp only [Piece.row]
    refine ⟨by omega,le_rfl,?_⟩
    intro x
    split
    · exact actual_selected_physical_evals_fit_d1225 _ _
    split
    · exact actual_selected_physical_evals_fit_d1225 _ _
    omega

lemma splitRows {d z : ℕ} (sz : z≤d*(2*d+1)) (i j : Fin 4) (ne : i≠j) :
    ∃ side : Fin d ⊕ Fin d → Bool, ∀ k,
      ((Piece.split i j ne side).row k).total =
      (if k=i then z else 0)+(if k=j then d*(2*d+1)-z else 0) := by
  obtain ⟨side,x,y⟩ := true_special_packet_exact_weight_destinations_dec25 sz
  have x1 : ∑ u,actualSingleSplitPerMarkArms1225 side u=z :=
    (actual_split_physical_evaluation_reads_exact_56_weights1225 side).trans x
  have y1 : ∑ u,actualSingleSplitPerMarkArms1225 (fun b=> !(side b)) u=d*(2*d+1)-z := by
    rw [actual_split_physical_evaluation_reads_exact_56_weights1225,←y]
    apply Finset.sum_congr rfl
    intro b _
    cases h : side b <;> simp
  refine ⟨side,?_⟩
  intro k
  change (∑ x : Fin (2*d+1), if k=i then actualSingleSplitPerMarkArms1225 side x else
      if k=j then actualSingleSplitPerMarkArms1225 (fun b=> !(side b)) x else 0) = _
  by_cases p : k=i
  · subst k
    simp only [if_neg ne,Nat.add_zero];exact x1
  by_cases q : k=j
  · subst k
    simp only [if_neg p,Nat.zero_add];exact y1
  simp [p,q]

/-- At each receiver even the unused pieces are provisionally reserved.
This gives the uniform 4(m+1) reservation of §8.78. -/
theorem readPieces {d m n : ℕ} {v : Fin 4→ℕ} (b : Bundles d m n v) :
    ∃ ps : List (Piece d), (ps.map Piece.extra).sum=n ∧
      ∀ k, ((ps.map (Piece.row k)).map MarkRow.size).sum=m ∧
        ((ps.map (Piece.row k)).map MarkRow.total).sum=v k := by
  induction b with
  | nil => exact ⟨[],by simp⟩
  | @whole m n p u v j small large pay prev ih =>
    obtain ⟨ps,hp,h⟩ := ih
    refine ⟨.full p small large j :: ps,by simp [Piece.extra,hp],?_⟩
    intro k
    obtain ⟨x,y⟩ := h k
    simp only [List.map_cons,List.sum_cons,x,y,pay]
    constructor
    · exact Nat.add_comm _ _
    change (∑ _ : Fin p,if k=j then d else 0)+u k=_
    by_cases e : k=j <;> simp [e,Nat.mul_comm,Nat.add_comm]
  | @special m n z u v i j ne size _ pay prev ih =>
    obtain ⟨ps,hp,h⟩ := ih
    obtain ⟨side,eq⟩ := splitRows size i j ne
    refine ⟨.split i j ne side :: ps,by simp [Piece.extra,hp,Nat.add_comm],?_⟩
    intro k
    obtain ⟨x,y⟩ := h k
    simp only [List.map_cons,List.sum_cons,x,y,pay,eq]
    exact ⟨Nat.add_comm _ _,by omega⟩
#print axioms readPieces
end
end RectangularH3.V24Central

end

/- V24RealRows.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 3000000
noncomputable section

lemma pullList {α : Type*} (f : α → ℕ) (l : List α) :
    (∑ j:Fin l.length,f (l.get j))=(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    change (∑ j:Fin (xs.length+1),f ((x::xs).get j))=_
    rw [Fin.sum_univ_succ]
    exact congrArg (fun a=>f x+a) ih

def seatRows (e k : ℕ) (rs : List MarkRow) : Prop :=
  Slots735 (n:=rs.length) e k (fun j=>(rs.get j).size) (fun j=>(rs.get j).arms)

def incoming {a : ℕ} {d : Fin a→ℕ} (ps : (i:Fin a)→List (Piece (d i))) (i : Fin a) :=
  let P := (finRotate a).symm
  (ps i).map (Piece.row 0) ++ (ps (P i)).map (Piece.row 1) ++
  (ps (P (P i))).map (Piece.row 2) ++ (ps (P (P (P i)))).map (Piece.row 3)

/-- The choices are made once for all receivers. Each member of a
special pair reads the same choices and the original per-mark arm counts. -/
def FourPlan (a b c : ℕ) : Prop :=
  let r := expected a b c
  let sig := r*(L a b+c)-a*b*c
  let M := balancedOwner100 a r
  let d := thirdDegree100 a b r
  let N := finRotate a
  let P := N.symm
  ∃ ps : (i:Fin a) → List (Piece (d i)),
    (∀ i, ((ps i).map Piece.extra).sum=3 ∧
      ∀ k, (((ps i).map (Piece.row k)).map MarkRow.size).sum=M i) ∧
    ∀ i, let g:=N (N i)
         let e:=c-b-d (P g)
         let k:=b-M g
         let cells:=r-b-d (P g)
         let rows:=incoming ps i
         M (N i)≥k ∧ (rows.map MarkRow.total).sum=nativeZtoTwoU6 a b c r sig i ∧
         k*e≤cells+(rows.map MarkRow.total).sum ∧ seatRows e k rows

theorem plan738 {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : FourPlan a b c := by
  let r := expected a b c
  let sig:=r*(L a b+c)-a*b*c
  let M:=balancedOwner100 a r
  let d:=thirdDegree100 a b r
  let N:=finRotate a
  let P:=N.symm
  obtain ⟨V,plans,_,cols,len⟩ := allPackets ha wide lo cap
  have h (i : Fin a) := readPieces (plans i)
  choose ps count eq using h
  have receipts := seatsOfData ha wide lo cap
  have pts := (physicalConstants ha wide lo cap).2.2.2.1
  refine ⟨ps,fun i=>⟨count i,fun k=>(eq i k).1⟩,?_⟩
  intro i
  let g:=N (N i)
  let e:=c-b-d (P g)
  let k:=b-M g
  let cells:=r-b-d (P g)
  let rows:=incoming ps i
  let u:=M i+M (P i)+M (P (P i))+M (P (P (P i)))
  let z:=nativeZtoTwoU6 a b c r sig i
  have mass : (rows.map MarkRow.total).sum=z := by
    unfold rows incoming
    simp only [List.map_append, List.sum_append]
    rw [(eq i 0).2,(eq (P i) 1).2,(eq (P (P i)) 2).2,(eq (P (P (P i))) 3).2]
    exact cols i
  have reserve : (rows.map MarkRow.size).sum=u := by
    unfold rows incoming
    simp only [List.map_append, List.sum_append]
    rw [(eq i 0).1,(eq (P i) 1).1,(eq (P (P i)) 2).1,(eq (P (P (P i))) 3).1]
  have hrow (j : Fin a) (t : Fin 4) (row : MarkRow)
      (mem : row∈(ps j).map (Piece.row t)) :
      row.size≤e ∧ ∀ l,row.arms l≤15 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    have hx := usedMarks x t
    exact ⟨hx.2.1.trans (len j g),fun l=>(hx.2.2 l).trans (pts j).2.1⟩
  have good (row) (mem : row∈rows) : row.size≤e ∧ ∀ j,row.arms j≤15 := by
    unfold rows incoming at mem
    simp only [List.mem_append] at mem
    rcases mem with ((h|h)|h)|h
    · exact hrow i 0 row h
    · exact hrow (P i) 1 row h
    · exact hrow (P (P i)) 2 row h
    · exact hrow (P (P (P i))) 3 row h
  have hcap (j:Fin rows.length) := good (rows.get j) (List.get_mem _ _)
  have cost := (receipts i).2 rows.length (fun j=>(rows.get j).size) (fun j=>(rows.get j).arms)
    (fun j=>(hcap j).1) (fun j=>(hcap j).2)
    ((pullList MarkRow.size rows).le.trans reserve.le) ((pullList MarkRow.total rows).trans mass)
  have q : k*e≤cells+(rows.map MarkRow.total).sum :=
    cost.1.trans (Nat.add_le_add_left (pullList MarkRow.total rows).le _)
  exact ⟨(receipts i).1,mass,q,cost.2⟩
#print axioms plan738
end
end RectangularH3.V24Central

end

/- V24Labels.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2400000
noncomputable section

def Piece.main {d : ℕ} : Piece d → ℕ
  | .full p .. => p
  | .split .. => d+1

def Piece.tail {d : ℕ} : Piece d → ℕ
  | .full .. => 0
  | .split .. => d

lemma Piece.count {d : ℕ} (q : Piece d) (i : Fin 4) :
    q.main+q.tail=(q.row i).size := by
  cases q with
  | full => rfl
  | split => simp only [Piece.main,Piece.tail,Piece.row];omega

def Piece.which {d : ℕ} (p : Piece d) (j : ℕ) : Fin 4 :=
  match p with
  | .full _ _ _ i => i
  | .split u v _ side =>
      if h:j<d then if side (.inl ⟨j,h⟩) then u else v
      else if h':d<j ∧ j<2*d+1 then if side (.inr ⟨j-d-1,by omega⟩) then u else v
      else u

/-- Physical directions for §7.38, s=2. -/
def sendTo {a : ℕ} (i : Fin a) (k : Fin 4) : Fin a :=
  let N:=finRotate a
  if k=0 then N (N i) else if k=1 then N (N (N i))
  else if k=2 then N (N (N (N i))) else N (N (N (N (N i))))

lemma sendValue {a : ℕ} (ha : 6≤a) (i : Fin a) (k : Fin 4) :
    (sendTo i k).val=(i.val+2+k.val)%a := by
  let _ : NeZero a := ⟨by omega⟩
  have next (j:Fin a) : (finRotate a j).val=(j.val+1)%a := by
    rw [finRotate_apply,Fin.val_add]
    have h : (1:Fin a).val=1 := by change 1%a=1;exact Nat.mod_eq_of_lt (by omega)
    rw [h]
  have eq (x n : ℕ) : (x%a+n)%a=(x+n)%a := Nat.mod_add_mod x a n
  fin_cases k <;> simp [sendTo,next,eq,Nat.add_assoc,-finRotate_apply]

lemma directions {a : ℕ} (ha : 6≤a) (i : Fin a) :
    Function.Injective (sendTo i) ∧ ∀ k, sendTo i k≠i ∧ sendTo i k≠finRotate a i := by
  have h (j : Fin 4) : (sendTo i j).val=i.val+2+j.val ∨
      (sendTo i j).val+a=i.val+2+j.val := by
    rw [sendValue ha]
    by_cases p : i.val+2+j.val<a
    · left;rw [Nat.mod_eq_of_lt p]
    right
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · intro k l e
    have := h k
    have := h l
    have := congrArg Fin.val e
    exact Fin.ext (by omega)
  intro k
  have := h k
  let _ : NeZero a := ⟨by omega⟩
  have v : (finRotate a i).val=(i.val+1)%a := by
    rw [finRotate_apply,Fin.val_add]
    have p : (1:Fin a).val=1 := by change 1%a=1;exact Nat.mod_eq_of_lt (by omega)
    rw [p]
  have w : (finRotate a i).val=i.val+1 ∨ (finRotate a i).val=0 := by
    rw [v]
    by_cases p:i.val+1<a
    · left;rw [Nat.mod_eq_of_lt p]
    right;rw [show i.val+1=a by omega,Nat.mod_self]
  constructor
  · intro e;have := congrArg Fin.val e;omega
  intro e
  have := congrArg Fin.val e
  have q : (finRotate a i).val=i.val+1 ∨ i.val+1=a := by
    by_cases p:i.val+1<a
    · left;rw [v,Nat.mod_eq_of_lt p]
    omega
  omega

variable {a b c r : ℕ} {d : Fin a→ℕ}
abbrev Groups (ps : (i:Fin a)→List (Piece (d i))) := (i:Fin a) × Fin (ps i).length
def part {ps : (i:Fin a)→List (Piece (d i))} (g : Groups ps) : Piece (d g.1) := (ps g.1).get g.2
abbrev Labels (ps : (i:Fin a)→List (Piece (d i))) :=
  (g:Groups ps) × Fin ((part g).main+(part g).tail)

theorem exactLabels (ps : (i:Fin a)→List (Piece (d i))) (ha : 0<a)
    (mass : ∀ i, (((ps i).map (Piece.row 0)).map MarkRow.size).sum=balancedOwner100 a r i) :
    Fintype.card (Labels ps)=r := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (balanced_owner_total100 ha)
  apply Finset.sum_congr rfl
  intro i _
  rw [←mass i,List.map_map,←pullList]
  apply Finset.sum_congr rfl
  intro j _
  exact Piece.count ((ps i).get j) 0
#print axioms exactLabels
#print axioms directions
end
end RectangularH3.V24Central

end

/- V24Frame.lean, Proof43 -/
section
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
open scoped BigOperators
set_option maxHeartbeats 2400000
noncomputable section

variable {a b c r : ℕ}
abbrev Order (a b c : ℕ) := thirdDegree100 a b (expected a b c)

structure Frame738 (a b c : ℕ) where
  ps : (i:Fin a)→List (Piece (Order a b c i))
  count : ∀ i, ((ps i).map Piece.extra).sum=3 ∧
    ∀ j, (((ps i).map (Piece.row j)).map MarkRow.size).sum=balancedOwner100 a (expected a b c) i
  e : Labels ps ≃ Fin (expected a b c)
  price : ∀ i, 2≤Order a b c i ∧ Order a b c i<16
  away : ∀ i, Function.Injective (sendTo i) ∧ ∀ j, sendTo i j≠i ∧ sendTo i j≠finRotate a i
  place :
    let r := expected a b c
    let sig := r*(L a b+c)-a*b*c
    let M := balancedOwner100 a r
    let d := thirdDegree100 a b r
    let N := finRotate a
    let P := N.symm
    ∀ i, let g:=N (N i)
         let ell:=c-b-d (P g)
         let k:=b-M g
         let cells:=r-b-d (P g)
         let rows:=incoming ps i
         M (N i)≥k ∧ (rows.map MarkRow.total).sum=nativeZtoTwoU6 a b c r sig i ∧
         k*ell≤cells+(rows.map MarkRow.total).sum ∧ seatRows ell k rows

theorem frame738 {a b c : ℕ} (ha : 25≤a) (wide : 16*a≤b)
    (lo : L a b+5≤c) (cap : c≤L a b+27) : Nonempty (Frame738 a b c) := by
  obtain ⟨ps,count,place⟩ := plan738 ha wide lo cap
  have capd := (physicalConstants ha wide lo cap).2.2.2.1
  have n := exactLabels ps (by omega : 0<a) (r:=expected a b c) (fun i=>(count i).2 0)
  let e := Fintype.equivOfCardEq (n.trans (Fintype.card_fin _).symm)
  exact ⟨⟨ps,count,e,fun i=>⟨(capd i).1,Nat.lt_succ_of_le (capd i).2.1⟩,
    directions (by omega),place⟩⟩

namespace Frame738
abbrev point (F : Frame738 a b c) (j : Fin (expected a b c)) := F.e.symm j
abbrev grp (F : Frame738 a b c) (j : Fin (expected a b c)) := (F.point j).1
def isTail (F : Frame738 a b c) (j : Fin (expected a b c)) :=
  decide ((part (F.grp j)).main≤(F.point j).2.val)
def ordinal (F : Frame738 a b c) (j : Fin (expected a b c)) :=
  if F.isTail j then (F.point j).2.val-(part (F.grp j)).main+1 else (F.point j).2.val+1
def recipient (F : Frame738 a b c) (j : Fin (expected a b c)) :=
  sendTo (F.grp j).1 ((part (F.grp j)).which (F.point j).2.val)

theorem recipient_outside (F : Frame738 a b c) (j : Fin (expected a b c)) :
    F.recipient j≠(F.grp j).1 ∧ F.recipient j≠finRotate a (F.grp j).1 :=
  (F.away _).2 _

def X (F : Frame738 a b c) : ListOf (expected a b c) a := fun j=>axis (F.grp j).1
def Xnext (F : Frame738 a b c) : ListOf (expected a b c) a := fun j=>axis (finRotate a (F.grp j).1)
def center (F : Frame738 a b c) (j : Fin (expected a b c)) : ℂ :=
  ((Fintype.equivFin (Groups F.ps)) (F.grp j)).val
def slopes (F : Frame738 a b c) :=
  truePacketSlopeDec25 F.grp (fun g=>(part g).main) (fun g=>(part g).tail) F.isTail F.ordinal 16
def velocity (F : Frame738 a b c) :=
  truePacketVelocityDec25 F.grp (fun g=>(part g).tail) F.isTail F.ordinal (fun j=>axis (F.recipient j))

def space (F : Frame738 a b c) (t : Raw (expected a b c) b c → ℂ) :=
  limitRows fun ρ=>limitRows fun τ=>separated F.X (rawY t) (rawZ t) F.Xnext
    (F.slopes ρ τ) (F.velocity ρ τ) F.center

/-- Remaining local geometric statements of 7.34--7.35. Each local
matrix may use a different sample, while the common open conditions and
the two nested degenerations have exactly the same labels and directions.
No surjectivity of the original Terracini map occurs in these hypotheses. -/
def LocalRows (F : Frame738 a b c) : Prop :=
  let σ:=Raw (expected a b c) b c
  ∃ (n : Fin a → ℕ) (h : ℕ)
    (M : (g:Fin a)→Matrix (Fin (n g)) (Fin b × Fin c) (MvPolynomial σ ℂ))
    (P : Fin h → MvPolynomial σ ℂ),
    (∀ i,P i≠0) ∧
    (∀ g,∃ t,Function.Surjective ((M g).map (MvPolynomial.eval t)).transpose.mulVec) ∧
    (∀ t,(∀ i, MvPolynomial.eval t (P i)≠0) → ∀ g j,
      originalComponentEmbed735 g ((M g).map (MvPolynomial.eval t) j) ∈ F.space t)

theorem grid (F : Frame738 a b c) (h : F.LocalRows) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,h,M,P,nz,localRank,rows⟩ := h
  exact grid_of_mixed_packet_original_polynomial_receivers_parametric_dec25
    F.X F.Xnext F.center rawY rawZ (fun _=>F.slopes) (fun _=>F.velocity)
    M P nz localRank rows

end Frame738

theorem notTwoButFrame32 : ¬twoAt 32 1537 1573 ∧ Nonempty (Frame738 32 1537 1573) :=
  ⟨notTwo32,frame738 (by decide) (by decide) (by decide) (by decide)⟩
#print axioms frame738
#print axioms Frame738.grid
#print axioms notTwoButFrame32
end
end RectangularH3.V24Central

end
