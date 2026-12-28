import Small675
namespace RectangularH3.Upper.Ridge
open V24U2
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 128000

theorem lowBound676 {l k w W d n : ℕ} (hk : 0<k) (hw : w≤W) (ht : W<l)
    (hd : d=l-W) (room : k*(k-1)≤k*d) (hn : n=k*d-k*(k-1)) :
    W+(k-1)≤l ∧ n*(l-w)≤d*(k*(l-w-(k-1))) := by
  have bd := Nat.le_of_mul_le_mul_left room hk
  have lim : k-1≤l-w := by omega
  have s := Nat.mul_le_mul_left (k*(k-1)) (show d≤l-w by omega)
  refine ⟨by omega,?_⟩
  rw [hn]
  zify [lim,room] at s ⊢
  nlinarith only [s]

/-- §8.112, (98a), (100), H = 0, evaluated at the single right endpoint W. -/
theorem short676 {l e c r k : ℕ} (hl : 0<l) (he : 2*l≤e) (hc : l<c)
    (price : c*e≤r*l) (hk : 2≤k) (v : smallWidth671 l c e k) :
    short674 l e c r k := by
  unfold smallWidth671 at v
  dsimp only at v
  obtain ⟨lt,room,_,_,_,_,_,gain,top,cap⟩ := v
  intro w range
  have ok : w≤l := by omega
  have cp : 0<c := by omega
  apply (exactTwo cp (show w≤e by omega) (r:=r) (B:=k*(l-w-(k-1)))).mpr
  intro p hp pe
  by_contra! fail
  obtain ⟨_,lo⟩ := lowBound676 (by omega : 0<k) range lt rfl room rfl
  let D:=1+r*w-c*p
  have right : 1+r*w≤D+c*p := by unfold D;omega
  change D+k*(l-w-(k-1))*(p-w)≤p*(e-p) at fail
  have cost := Nat.mul_le_mul_right w price
  have orig := Nat.mul_le_mul_left l right
  have pl : l≤e := by omega
  have pd : 0<l-(2*k-3) := by omega
  zify [hp,pe,ok,pl] at fail lo gain
  zify at orig cost hl he ok hp pd top cap range
  apply small675 hl he (Int.natCast_nonneg w) ok hp pd lo gain top cap range
    (Int.natCast_nonneg D) _ fail
  linarith only [orig,cost,hl]

theorem paper676 {l e c r k : ℕ} (hl : 0<l) (he : 2*l≤e) (hc : l<c)
    (price : c*e≤r*l) (hk : 2≤k) (v : smallWidth671 l c e k) :
    ¬record674 l e c r k := by
  have short := short676 hl he hc price hk v
  unfold smallWidth671 at v
  dsimp only at v
  obtain ⟨lt,room,_,hb,ha,hc',h98,_⟩ := v
  have lim := (lowBound676 (by omega : 0<k) (le_refl _) lt rfl room rfl).1
  exact impossible674 hl he hc price hk lim (by rw [Nat.mul_right_comm]; exact ha) hb hc' h98 short

#print axioms lowBound676
#print axioms short676
#print axioms paper676
end RectangularH3.Upper.Ridge
