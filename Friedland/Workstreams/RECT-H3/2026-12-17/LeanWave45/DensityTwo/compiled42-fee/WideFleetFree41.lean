import WideFleet40
import EchoForestBill40

/-! The previous integer donor is enough for the sharp fee branch at
a≥13. No unexpanded ticket, no small-width donor, no external chart,
and no further width hypothesis is used here. -/
namespace RectangularH3.Wide29.Forest39.Fleet.Plain
variable {s b c δ R n h : ℕ}

theorem width (hs : 11≤s) (ha : s+2≤b) (hd : 1≤δ)
    (fee : (s+2)*δ*(2*s+δ)<Invoice.toll (s+2) 2 b δ*(2*(b+s)+δ)) :
    27≤b ∧ 36*δ≤b+s := by
  have u := fee.trans_le (Nat.mul_le_mul_right _ (show Invoice.toll (s+2) 2 b δ≤4
    from Nat.sub_le _ _))
  have v := (Nat.mul_le_mul (Nat.mul_le_mul_right δ (show 13≤s+2 by omega))
    (show 23≤2*s+δ by omega)).trans_lt u
  have z : 36*δ≤b+s := by omega
  refine ⟨?_,z⟩
  by_contra! e
  have d : δ=1 := by omega
  subst δ
  rw [Nat.mul_one] at u
  have w := (Nat.mul_le_mul_right (2*s+1) (show 13≤s+2 by omega)).trans_lt u
  have a : s=11 := by omega
  have t : b=26 := by omega
  subst s b
  exact (by decide : ¬ (11+2)*1*(2*11+1)<Invoice.toll (11+2) 2 26 1*(2*(26+11)+1)) fee

theorem length (hs : 11≤s) (ha : s+2≤b) (hb : 27≤b)
    (hr : R+2*s+δ=s*b) (hp : 36*δ≤b+s)
    (hx : R*(b+s)<(2*(b+s)+δ+1)*c+(b+s)) : 130≤c := by
  by_contra! no
  have v := Nat.mul_le_mul_right (b-2) hs
  rw [Nat.mul_sub s b 2,Nat.mul_comm s 2] at v
  have lo := Nat.mul_le_mul_right (b+s) (show 270≤R by omega)
  have hi := Nat.mul_le_mul_left (2*(b+s)+δ+1) (show c≤129 by omega)
  omega

theorem meter (hs : 11≤s) (hr : R+2*s+δ=s*b)
    (hn : 2*c+n=R) (hd : 1≤δ) (hu : δ≤2*s+10 ∨ 2*((b+s)%δ)≤2*s+4+δ)
    (charge : s*δ≤2*n) : c≤n*min (b+5) ((b+s)/δ) := by
  rcases le_total (b+5) ((b+s)/δ) with a|a
  · rw [min_eq_left a]
    have t : s≤s*δ := Nat.le_mul_of_pos_right _ hd
    have w := Nat.mul_le_mul_right b (t.trans charge)
    rw [Nat.mul_assoc] at w
    rw [Nat.mul_add]
    omega
  rw [min_eq_right a]
  let k := (b+s)/δ
  let r := (b+s)%δ
  have div : δ*k+r=b+s := Nat.div_add_mod _ _
  have tax : s*r≤s*s+2*s+δ+n := by
    rcases hu with u|u
    · have w := Nat.mul_le_mul_left (s-2) u
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_add s,Nat.mul_left_comm s 2,
        Nat.mul_comm s 10] at w
      have v := Nat.mul_le_mul_left s (show r+1≤δ from Nat.mod_lt _ (by omega))
      rw [Nat.mul_add,Nat.mul_one] at v
      omega
    change 2*r≤2*s+4+δ at u
    have w := Nat.mul_le_mul_left s u
    rw [Nat.mul_left_comm s 2 r,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm s 2 s,
      Nat.mul_comm s 4] at w
    omega
  have pay : s*b+s*s≤2*(n*k)+s*r := by
    calc
      _ = s*(b+s) := by ring
      _ = s*δ*k+s*r := by rw [←div];ring
      _ ≤ 2*n*k+s*r := Nat.add_le_add_right (Nat.mul_le_mul_right _ charge) _
      _ = _ := by ring
  change c≤n*k
  omega

theorem room (hc : 130≤c) (hh : 31≤h) : c≤c/26*h := by
  have u := Nat.mul_le_mul_left (c/26) hh
  omega

theorem charged_grid (H : Strict (s+2) b c) (hs : 11≤s)
    (he : deficit (s+2) b c=2*(b+s)+δ) (hd : 1≤δ) (hu : δ≤2*s+10 ∨ 2*((b+s)%δ)≤2*s+4+δ)
    (fee : (s+2)*δ*(2*s+δ)<Invoice.toll (s+2) 2 b δ*(2*(b+s)+δ)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have a := H.ordered₁
  obtain ⟨hb,hp⟩ := width hs a hd fee
  obtain ⟨hr,hv,hx⟩ := Joint38.actual H (by omega) he
  rw [Nat.add_sub_cancel] at hr
  have hc := length hs a hb hr hp hx
  rw [Nat.add_mul,show 2*(b+s)*c=2*c*(b+s) by ring] at hv
  have d := Nat.mul_pos (show 0<δ by omega) (show 0<c by omega)
  have e : 2*c+(expected (s+2) b c-2*c)=expected (s+2) b c := by
    have g : 2*c<expected (s+2) b c := by
      by_contra! g
      have w := Nat.mul_le_mul_right (b+s) g
      omega
    omega
  have v : δ*c≤(expected (s+2) b c-2*c)*(b+s) := by rw [Nat.sub_mul];omega
  have charge := Invoice.charged rfl hr e v (by omega) fee
  have r := meter hs hr e hd hu charge
  let h := min (b+5) ((b+s)/δ)
  have hh : 31≤h := le_min (by omega)
    ((Nat.le_div_iff_mul_le (show 0<δ by omega)).mpr (by omega))
  have wide : h≤b+(7-2) := min_le_left _ _
  have price : δ*h≤b+s :=
    (Nat.mul_le_mul_left δ (show h≤(b+s)/δ from min_le_right _ _)).trans (Nat.mul_div_le _ _)
  exact pay (A:=7) (l:=26) H (by omega) (by decide) he (by decide) (by omega)
    (by decide) (by omega : 26≤h) wide (by decide) price (room hc hh) r Flow.line7

#print axioms width
#print axioms length
#print axioms meter
#print axioms charged_grid
end RectangularH3.Wide29.Forest39.Fleet.Plain
