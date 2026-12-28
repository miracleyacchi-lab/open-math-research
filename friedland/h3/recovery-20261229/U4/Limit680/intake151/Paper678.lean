import Full677
namespace RectangularH3.Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 128000

/-- Necessary numerical data if the paper's estimates hold on one record. -/
def profile678 (l e c r k : ℕ) : Prop :=
  ∃ t w p D : ℕ, w≤l ∧ w≤p ∧ p≤e ∧ t≤k ∧
    1+r*w≤D+c*p ∧
    (2*(t-2)≤w → D+(p-w)*(l-w)≤w*(e-p)) ∧
    D+(p-w)*(l-w)≤w*(e-p)+(k-2)*(p-w) ∧
    D+k*(l-w)*(p-w)≤p*(e-p)+min (overlap673 k p w) (k*(k-1)*(p-w))

/-- (98a) and (100). K=n/d. The supplied H is scaled by d*l².
    H can be any upper bound satisfying the final budget. -/
def test678 (l e c k : ℕ) : Prop :=
  let W:=2*k-3
  let d:=l-W
  let n:=k*d-k*(k-1)
  let H:=n*l*l+2*e*d*W-(d*l*(e+c)+n*l*W)
  W<l ∧ k*(k-1)≤k*d ∧ e≤k*(l-k+1) ∧ e≤(k-1)*l ∧
    e*e≤k*l*(e-l) ∧ l*l≤((k-1)*l-e)*(c-l) ∧ l*l≤(e-l)*(c-l) ∧
    d*(e*e)≤n*l*(e-l) ∧ n*l≤2*e*d ∧
    H*(l*d+(k-2)*e)≤(n*l*(e-l)-d*(e*e))*d*(c-l)

instance (l e c k : ℕ) : Decidable (test678 l e c k) := by
  unfold test678;dsimp only;infer_instance

theorem paper678 {l e c r k : ℕ} (hl : 0<l) (he : 2*l≤e) (hc : l<c)
    (price : c*e≤r*l) (hk : 2≤k) (test : test678 l e c k) :
    ¬profile678 l e c r k := by
  unfold test678 at test
  dsimp only at test
  obtain ⟨lt,room,_,hb,ha,hc',h98,gain,top,credit⟩ := test
  rintro ⟨t,w,p,D,hw,hp,pe,ht,h48,h49,relax,h50⟩
  have range := restrict673 hl he hc price hw hp pe hk ht ha hb hc' h98 h48 h49
    (h50.trans (Nat.add_le_add_left (min_le_left _ _) _))
  obtain ⟨lim,lo⟩ := lowBound676 (by omega : 0<k) range lt rfl room rfl
  have b := h50.trans (Nat.add_le_add_left (min_le_right _ _) _)
  have eq : k*(l-w-(k-1))*(p-w)+k*(k-1)*(p-w)=k*(l-w)*(p-w) := by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have fail : D+k*(l-w-(k-1))*(p-w)≤p*(e-p) := by omega
  let W:=2*k-3
  let d:=l-W
  let n:=k*d-k*(k-1)
  let H:=n*l*l+2*e*d*W-(d*l*(e+c)+n*l*W)
  have cap : n*l*l+2*e*d*W≤d*l*(e+c)+n*l*W+H := by unfold H;omega
  have md : d≤l-w := by unfold d W;omega
  have pd : 0<d := by unfold d W;omega
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l h48
  have pl : l≤e := by omega
  have cl : l≤c := hc.le
  zify [gain,cl] at credit
  rw [Nat.cast_sub pl] at credit
  zify [hp,pe,hw,pl] at fail relax lo gain md
  zify at orig cost hl he hc hw hp pd top cap range
  apply full677 hl he (Int.natCast_nonneg w) hw hp pd lo gain top cap range
    (Int.natCast_nonneg D) _ hc md (Int.natCast_nonneg (k-2)) (Int.natCast_nonneg H) relax _ fail
  · linarith only [orig,cost,hl]
  · exact credit

#print axioms paper678
end RectangularH3.Upper.Ridge
