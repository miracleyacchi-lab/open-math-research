import Plateau
import Mathlib.Tactic.Ring
namespace RectangularH3
open scoped Nat

theorem even_short_rank_data2113 {a m : ℕ} (ha : 7≤a) (hm : 5≤m) :
    let q := (a+3)/4
    let D := 4*m+2*a-3
    let s := a-4*(q-1)
    1≤s ∧ s≤4 ∧ a*(2*m)*(2*m+a-1)=a*m*(D+1) ∧
      a*m≤q*D ∧
      (expected a (2*m) (2*m+a-1)=a*m+q ↔ (q-1)*(2*a-3)<s*m) := by
  dsimp only
  let q := (a+3)/4
  let D := 4*m+2*a-3
  let s := a-4*(q-1)
  change 1≤s ∧ s≤4 ∧ a*(2*m)*(2*m+a-1)=a*m*(D+1) ∧
      a*m≤q*D ∧ (expected a (2*m) (2*m+a-1)=a*m+q ↔ (q-1)*(2*a-3)<s*m)
  have hq : a≤4*q ∧ 4*q<a+4 := by dsimp [q]; omega
  have hq0 : 1≤q := by omega
  have hs : 4*(q-1)≤a := by omega
  have hs' : a=4*(q-1)+s := by dsimp [s]; omega
  have hsl : 1≤s := by dsimp [s]; omega
  have hsu : s≤4 := by dsimp [s]; omega
  have hD : 0<D := by dsimp [D]; omega
  have hDen : a+2*m+(2*m+a-1)-2=D := by dsimp [D]; omega
  have hDsum : D=4*m+(2*a-3) := by dsimp [D]; omega
  have hN : a*(2*m)*(2*m+a-1)=a*m*(D+1) := by
    have hh : 2*(2*m+a-1)=D+1 := by dsimp [D]; omega
    calc
      _ = a*m*(2*(2*m+a-1)) := by ring
      _ = a*m*(D+1) := by rw [hh]
  have hU : a*m≤q*D := by
    have hl := Nat.mul_le_mul_right m hq.1
    have hu : q*(4*m)≤q*D := Nat.mul_le_mul_left q (by omega)
    calc
      _ ≤ (4*q)*m := hl
      _ = q*(4*m) := by ring
      _ ≤ q*D := hu
  have hR : 0<a*m+q := by omega
  refine ⟨hsl,hsu,hN,hU,?_⟩
  unfold expected
  rw [hDen,hN,ceil_eq_iff hD hR]
  rw [show a*m+q-1=a*m+(q-1) by omega]
  have hL : D*(a*m+(q-1))<a*m*(D+1) ↔ (q-1)*D<a*m := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have e : D*(a*m)=a*m*D := by ring
    have e' : D*(q-1)=(q-1)*D := Nat.mul_comm _ _
    rw [e,e']
    omega
  have hUpper : a*m*(D+1)≤D*(a*m+q) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have e : D*(a*m)=a*m*D := by ring
    have e' : D*q=q*D := Nat.mul_comm _ _
    rw [e,e']
    omega
  rw [hL]
  have hThresh : (q-1)*D<a*m ↔ (q-1)*(2*a-3)<s*m := by
    have e1 : (q-1)*D = (q-1)*(4*m)+(q-1)*(2*a-3) := by rw [hDsum,Nat.mul_add]
    have e2 : a*m=(q-1)*(4*m)+s*m := by rw [hs']; ring
    rw [e1,e2]
    omega
  exact ⟨fun hh=>hThresh.mp hh.1,fun hh=>⟨hThresh.mpr hh,hUpper⟩⟩

theorem even_short_boundary_9_30_2113 : expected 9 60 68 ≠ 9*30+(9+3)/4 := by
  have h := (even_short_rank_data2113 (a:=9) (m:=30) (by decide) (by decide)).2.2.2.2
  exact fun he => (by decide : ¬ ((9+3)/4-1)*(2*9-3)<(9-4*((9+3)/4-1))*30) (h.mp he)

theorem even_short_boundary_9_31_2113 : expected 9 62 70 = 9*31+(9+3)/4 := by
  apply (even_short_rank_data2113 (a:=9) (m:=31) (by decide) (by decide)).2.2.2.2.mpr
  decide +kernel

#print axioms even_short_rank_data2113
#print axioms even_short_boundary_9_30_2113
#print axioms even_short_boundary_9_31_2113
end RectangularH3
