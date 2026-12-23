import P44RankTopScope1015
namespace RectangularH3.Backwards107
theorem first_deficit_exact_rank_top1059 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c = L a b + 1) :
    let q := a-1
    let d := q*(q+1)/(b+q)
    expected a b c = q*(b-1) ∧ deficit a b c = b+q ∧
    d<q ∧
    smallRankHigh0225 a b (expected a b c) =
      min (Upper a b-1) (q*(b-2)+d) ∧
    smallRankHigh0225 a b (expected a b c)=q*(b-2)+d ∧
    expected a b c-smallRankHigh0225 a b (expected a b c)=q-d := by
  let q:=a-1
  let r:=expected a b c
  let e:=deficit a b c
  let d:=q*(q+1)/(b+q)
  have hqa : q+1=a := by dsimp [q]; have := hs.first; omega
  have hq : 3≤q := by dsimp [q]; have := hs.first; omega
  have hb' := hs.ordered₁
  have hL : L a b=b+q-1 := by unfold L; omega
  have hE : e=b+q := by dsimp [e];rw [he,hL];omega
  have hrange := strict_rank_range0143 hs
  have hRE : r+e=a*b := by
    dsimp [r,e,deficit]
    have h:=hrange.2
    omega
  have hR : r+q=q*b := by
    rw [←hqa] at hRE
    rw [hE,Nat.add_mul,one_mul] at hRE
    omega
  have hr : r=q*(b-1) := by
    have h := Nat.mul_add q (b-1) 1
    rw [show b-1+1=b by omega,Nat.mul_one] at h
    omega
  have hprod : r*L a b=q*(q+1)+(q*(b-2))*e := by
    rw [hL,hE,hr]
    have hLsum : b+q-1=(b-1)+q := by omega
    rw [hLsum]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (by omega : 1≤b), Nat.cast_sub (by omega : 2≤b)]
    ring
  have hp : 0<b+q := by omega
  have hlt : d<q := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have hc : q+1<b+q := by omega
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hc (show 0<q by omega)
  have hfloor : r*L a b/e=q*(b-2)+d := by
    rw [hprod,Nat.add_mul_div_right _ _ (by omega : 0<e),hE]
    change d+q*(b-2)=q*(b-2)+d
    omega
  have hsum : q*(b-2)+q=q*(b-1) := by
    rw [←Nat.mul_succ,show (b-2).succ=b-1 by omega]
  have hupper : q*(b-2)+d≤Upper a b-1 := by
    unfold Upper
    change q*(b-2)+d≤q*(b-1)-1
    omega
  have htop : smallRankHigh0225 a b r=q*(b-2)+d := by
    unfold smallRankHigh0225
    change min (Upper a b-1) (r*L a b/e)=q*(b-2)+d
    rw [hfloor,min_eq_right hupper]
  change r=q*(b-1) ∧ e=b+q ∧ d<q ∧
    smallRankHigh0225 a b r = min (Upper a b-1) (q*(b-2)+d) ∧
    smallRankHigh0225 a b r=q*(b-2)+d ∧
    r-smallRankHigh0225 a b r=q-d
  exact ⟨hr,hE,hlt,htop.trans (min_eq_right hupper).symm,htop,by omega⟩

theorem first_deficit_capacity_exact1059 {a b c : ℕ} (hs : Strict a b c)
    (he : deficit a b c = L a b + 1)
    (ht : c=smallRankHigh0225 a b (expected a b c)) :
    expected a b c≤(expected a b c-c)*(b+3) ↔
    ((a-1)*a/(b+(a-1)))*(b+3)≤4*(a-1) := by
  obtain ⟨hr,_,hd,_,_,hk⟩ := first_deficit_exact_rank_top1059 hs he
  let q:=a-1
  let d:=q*(q+1)/(b+q)
  change expected a b c=q*(b-1) at hr
  change d<q at hd
  change expected a b c-smallRankHigh0225 a b (expected a b c)=q-d at hk
  rw [←ht] at hk
  have hqa : q+1=a := by dsimp[q];have :=hs.first;omega
  have hsum : (q-d)*(b+3)+d*(b+3)=q*(b+3) := by
    rw [←Nat.add_mul,show q-d+d=q by omega]
  have hcap : q*(b+3)=q*(b-1)+4*q := by
    have :=hs.first
    have :=hs.ordered₁
    rw [show b+3=(b-1)+4 by omega,Nat.mul_add]
    omega
  change expected a b c≤(expected a b c-c)*(b+3) ↔ (q*a/(b+q))*(b+3)≤4*q
  rw [hk,hr,←hqa]
  change q*(b-1)≤(q-d)*(b+3) ↔ d*(b+3)≤4*q
  omega
#print axioms first_deficit_exact_rank_top1059
#print axioms first_deficit_capacity_exact1059
end RectangularH3.Backwards107
