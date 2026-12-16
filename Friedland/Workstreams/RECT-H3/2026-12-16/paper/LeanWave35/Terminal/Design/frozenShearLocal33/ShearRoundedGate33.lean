import ShearLocal33
import SingleGate30

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

theorem rounded_shared {a b c r q p : ℕ} (hab : a≤b) (hc : c≠1)
    (ha : a<q) (hb : q≤b) (hmax : 2*q≤3*a) (hs : 4≤2*a-q)
    (hp : 3≤p) (hpa : p≤a)
    (hcost : expense (2*a-q) (q-a) (b-q)≤r) (hpair : 2*(a*b)≤2*r+p*L a b)
    (hm : minPairPlanes c*p+maxTriplePlanes c*q≤r) : GridSpan a b c r := by
  classical
  let s := 2*a-q
  let d := q-a
  have hq : q=s+2*d := by unfold s d;omega
  have hA : a=s+d := by unfold s d;omega
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hpair
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Owner s d)≤r := by
    rw [hP,card_owner,←hq]
    exact hm
  have hG := Hetero.join_mix hM mark (dir (s:=s) (d:=d)) hF
    (rounded_local (s:=s) (d:=d) (f:=b-q) hs (by unfold d s;omega : d≤s)
      hA (by rw [←hq];omega) hcost)
  rw [hcv]
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 3] using hG


/-- Choose integer pair size by its exact local cost. If rounding up is
necessary the price overruns by at most two units per pair plane. -/
theorem pair_price {a b c r q : ℕ} (hc : c≠1) (h0 : 5≤q) (hmax : 2*q≤3*a)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hready : Ready29 a b c q r) :
    ∃ p, 3≤p ∧ p≤a ∧ 2*(a*b)≤2*r+p*L a b ∧
      minPairPlanes c*p+maxTriplePlanes c*q≤r := by
  let u := minPairPlanes c
  let v := maxTriplePlanes c
  have hcv : c=2*u+3*v := by
    unfold u v maxTriplePlanes minPairPlanes
    split <;> omega
  by_cases small : 2*(a*b)≤2*r+(2*q/3)*L a b
  · let p := 2*q/3
    have hp : 3*p≤2*q := by unfold p;omega
    refine ⟨p,by unfold p;omega,by omega,small,?_⟩
    have step : 3*(u*p+v*q) ≤ c*q := by
      calc
        _ = u*(3*p)+3*v*q := by ring
        _ ≤ u*(2*q)+3*v*q := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
        _ = _ := by rw [hcv];ring
    change u*p+v*q≤r
    omega
  let p := (2*q+2)/3
  have hpair : 2*(a*b)≤2*r+p*L a b := by
    have he := Nat.mul_le_mul_right (L a b) (show 2*q≤3*p by unfold p;omega)
    rw [Nat.mul_assoc 2 q,Nat.mul_assoc 3 p] at he
    omega
  refine ⟨p,by unfold p;omega,by unfold p;omega,hpair,?_⟩
  change u*p+v*q≤r
  by_cases h2 : q%3=2
  · have hp : 3*p=2*q+2 := by unfold p;omega
    have hbudget : c*q+2*u≤3*r := by
      have hmul := Nat.mul_mod c q 3
      rw [h2] at hmul
      unfold Ready29 at hready
      unfold u minPairPlanes
      split <;> omega
    have step : 3*(u*p+v*q)=c*q+2*u := by
      calc
        _ = u*(3*p)+3*v*q := by ring
        _ = _ := by rw [hp,hcv];ring
    omega
  have hp : 3*p≤2*q+1 := by unfold p;omega
  have step : 3*(u*p+v*q)≤c*q+u := by
    calc
      _ = u*(3*p)+3*v*q := by ring
      _ ≤ u*(2*q+1)+3*v*q := Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _
      _ = _ := by rw [hcv];ring
  have hu : u≤2 := by unfold u minPairPlanes;split <;> omega
  omega

theorem rounded_grid {a b c r q : ℕ} (hab : a≤b) (hc : c≠1)
    (ha : a<q) (hb : q≤b) (hmax : 2*q≤3*a) (hs : 4≤2*a-q)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r)
    (hready : Ready29 a b c q r) (hprice : expense (2*a-q) (q-a) (b-q)≤r) :
    GridSpan a b c r := by
  obtain ⟨p,hp,hpa,hpco,hpm⟩ := pair_price hc (by omega) hmax hcost hm hready
  exact rounded_shared hab hc ha hb hmax hs hp hpa hprice hpco hpm

#print axioms rounded_shared
#print axioms pair_price
#print axioms rounded_grid
end RectangularH3.ShortPencil.Steiner.Directed.Shear


namespace RectangularH3.ShortPencil.Steiner.Directed.Shear

def cap33 (a b c r : ℕ) := min b (min (3*a/2) (min (2*a-4) (3*r/c)))
def best33 (a b c r : ℕ) :=
  let q := cap33 a b c r
  if Ready29 a b c q r then q else q-1

def Gate33 (a b c r : ℕ) : Prop :=
  let q := best33 a b c r
  a≤b ∧ 2≤c ∧ a<q ∧ 3*(a*b)≤3*r+q*L a b ∧ expense (2*a-q) (q-a) (b-q)≤r

instance (a b c r : ℕ) : Decidable (Gate33 a b c r) := by unfold Gate33;infer_instance

theorem best33_ready (a b c r : ℕ) :
    best33 a b c r≤cap33 a b c r ∧ Ready29 a b c (best33 a b c r) r := by
  unfold best33
  dsimp only
  split
  · exact ⟨le_rfl,by assumption⟩
  · rename_i e
    unfold Ready29 at e
    exact ⟨by omega,.inl (by omega)⟩

theorem gate_iff33 {a b c r : ℕ} :
    Gate33 a b c r ↔ a≤b ∧ 2≤c ∧ ∃ q, a<q ∧ q≤b ∧ 2*q≤3*a ∧
      4≤2*a-q ∧ 3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r ∧ Ready29 a b c q r ∧
      expense (2*a-q) (q-a) (b-q)≤r := by
  constructor
  · rintro ⟨hab,hc,ha,hco,hp⟩
    obtain ⟨hb,hR⟩ := best33_ready a b c r
    unfold cap33 at hb
    refine ⟨hab,hc,_,ha,by omega,by omega,by omega,hco,?_,hR,hp⟩
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0<c)).mp (by omega)
  rintro ⟨hab,hc,q,ha,hb,hmax,hs,hco,hm,hR,hp⟩
  have hQ : q≤cap33 a b c r := by
    have ht : q≤3*r/c := (Nat.le_div_iff_mul_le (by omega : 0<c)).mpr (by rwa [Nat.mul_comm])
    unfold cap33;omega
  let m := best33 a b c r
  have hl : q≤m := by
    unfold m best33
    dsimp only
    split
    · exact hQ
    · rename_i h
      have hne : q≠cap33 a b c r := fun e => h (e ▸ hR)
      omega
  have hc' := hco.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (L a b) hl) (3*r))
  refine ⟨hab,hc,ha.trans_le hl,hc',?_⟩
  change expense (2*a-m) (m-a) (b-m)≤r
  rcases eq_or_lt_of_le hl with he | ht
  · rwa [←he]
  have hu := (best33_ready a b c r).1
  change m≤cap33 a b c r at hu
  unfold cap33 at hu
  have hz : 2*a-m+2*(m-a)=m := by omega
  apply price_enough (s:=2*a-m) (d:=m-a) (f:=b-m) (a:=a) (b:=b)
    (by omega) (by omega) (by omega) (by rwa [hz])
  right;right
  rw [hz]
  have hL : 2≤L a b := by unfold L;omega
  have hy := Nat.mul_le_mul_right (L a b) (show q+1≤m from ht)
  rw [Nat.add_mul,Nat.one_mul] at hy
  omega

theorem gate_grid33 {a b c r : ℕ} (h : Gate33 a b c r) : GridSpan a b c r := by
  obtain ⟨hab,hc,q,ha,hb,hmax,hs,hco,hm,hR,hp⟩ := gate_iff33.mp h
  exact rounded_grid hab (by omega) ha hb hmax hs hco hm hR hp

#print axioms best33_ready
#print axioms gate_iff33
#print axioms gate_grid33
end RectangularH3.ShortPencil.Steiner.Directed.Shear
