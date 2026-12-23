import Plateau
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace RectangularH3.WidthStep
open scoped Nat
/-- V24 §5.9, exact integer correction, without real division. -/
theorem width_numerator_identity1225 {a b d : ℕ} (ha : 4≤a) (hab : a≤b)
    (hd : d≤a-2) :
    4*(a*b*(b+d)) =
      (a*(2*b+d-a+2))*(a+b+(b+d)-2)+a*((a-2)^2-d^2) := by
  apply Int.ofNat_inj.mp
  have hi : d^2≤(a-2)^2 := Nat.pow_le_pow_left hd _
  push_cast [Nat.cast_sub (show a≤2*b+d by omega),
    Nat.cast_sub (show 2≤a+b+(b+d) by omega),Nat.cast_sub hi,
    Nat.cast_sub (show 2≤a by omega)]
  ring

theorem width_stable_rank1225 {a b d : ℕ} (ha : 4≤a) (hab : a≤b)
    (hd : d≤a-2) (hSmall : a*((a-2)^2-d^2)<a+b+(b+d)-2) :
    expected a b (b+d) =
      if d=a-2 then (a*(2*b+d-a+2)+3)/4
      else (a*(2*b+d-a+2)+4)/4 := by
  let D:=a+b+(b+d)-2
  let N:=a*b*(b+d)
  let S:=a*(2*b+d-a+2)
  let K:=a*((a-2)^2-d^2)
  have hI : 4*N=S*D+K := width_numerator_identity1225 ha hab hd
  have hK : K<D := hSmall
  have hD : 0<D := by dsimp[D]; omega
  have hS : 16≤S := by
    change 4*4≤a*(2*b+d-a+2)
    exact Nat.mul_le_mul ha (show 4≤2*b+d-a+2 by omega)
  have hz : K=0↔d=a-2 := by
    constructor
    · intro h
      have hk : (a-2)^2-d^2=0 := (Nat.mul_eq_zero.mp h).resolve_left (by omega)
      by_contra! hn
      have ht : d<a-2 := lt_of_le_of_ne hd hn
      have hN := Nat.pow_lt_pow_left ht (by decide : 2≠0)
      omega
    · intro h
      simp [K,h]
  split
  next hh =>
    let q:=(S+3)/4
    have hq:0<q := by dsimp[q]; omega
    have hk := hz.mpr hh
    change N ⌈/⌉ D=q
    rw [ceil_eq_iff hD hq]
    have hL : 4*(q-1)<S := by dsimp[q]; omega
    have hU : S≤4*q := by dsimp[q]; omega
    have hl := Nat.mul_lt_mul_of_pos_right hL hD
    have hu := Nat.mul_le_mul_right D hU
    rw [hk,add_zero] at hI
    constructor
    · by_contra! hn
      have hn' := Nat.mul_le_mul_left 4 hn
      rw [show 4*(D*(q-1))=(4*(q-1))*D by ring] at hn'
      omega
    · by_contra! hn
      have hn' := Nat.mul_lt_mul_of_pos_left hn (by decide : 0<4)
      rw [show 4*(D*q)=(4*q)*D by ring] at hn'
      omega
  next hh =>
    let q:=(S+4)/4
    have hq:0<q := by dsimp[q];omega
    have hk : 0<K := by have hh' := mt (hz.mp) hh;omega
    change N ⌈/⌉ D=q
    rw [ceil_eq_iff hD hq]
    have hL : 4*(q-1)≤S := by dsimp[q];omega
    have hU : S+1≤4*q := by dsimp[q];omega
    have hl := Nat.mul_le_mul_right D hL
    have hu := Nat.mul_le_mul_right D hU
    rw [Nat.add_mul,Nat.one_mul] at hu
    constructor
    · by_contra! hn
      have hn' := Nat.mul_le_mul_left 4 hn
      rw [show 4*(D*(q-1))=(4*(q-1))*D by ring] at hn'
      omega
    · by_contra! hn
      have hn' := Nat.mul_lt_mul_of_pos_left hn (by decide : 0<4)
      rw [show 4*(D*q)=(4*q)*D by ring] at hn'
      omega

/-- The two-step increment is exactly a once the width correction is <1/4. -/
theorem width_stable_increment1225 {a b d : ℕ} (ha : 4≤a) (hab : a≤b)
    (hd : d≤a-2) (hSmall : a*((a-2)^2-d^2)<a+b+(b+d)-2) :
    expected a (b+2) (b+d+2)=expected a b (b+d)+a := by
  have hl := width_stable_rank1225 ha hab hd hSmall
  have hr := width_stable_rank1225 (b:=b+2) ha (by omega) hd (by omega)
  rw [show b+d+2=b+2+d by omega,hr,hl]
  have hS : a*(2*(b+2)+d-a+2)=a*(2*b+d-a+2)+4*a := by
    rw [show 2*(b+2)+d-a+2=(2*b+d-a+2)+4 by omega,Nat.mul_add]
    ring
  rw [hS]
  split <;> omega

#print axioms width_numerator_identity1225
#print axioms width_stable_rank1225
#print axioms width_stable_increment1225
end RectangularH3.WidthStep
