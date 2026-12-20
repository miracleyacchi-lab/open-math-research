import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem matching_residue_generic_next (N L : ℕ) (hL : 6 ≤ L) :
    let c := L+3
    let D := L+c
    let R := (N*c) ⌈/⌉ D
    N-R ≤ (R/c)*L ↔ N%D ≤ 2 ∨ N%D+1 = D := by
  let c := L+3
  let D := L+c
  let q := N/D
  let r := N%D
  let k := (r*c) ⌈/⌉ D
  have hc : 0<c := by dsimp [c]; omega
  have hD : 0<D := by dsimp [D,c]; omega
  have hr : r<D := Nat.mod_lt _ hD
  have hN : N=D*q+r := by rw [Nat.add_comm]; exact (Nat.mod_add_div N D).symm
  have bound (j : ℕ) : k≤j ↔ r*c≤D*j := ceilDiv_le_iff_le_mul hD
  have shift : (N*c) ⌈/⌉ D = c*q+k := by
    apply Nat.le_antisymm
    · apply (ceilDiv_le_iff_le_mul hD).mpr
      have hx := (bound k).mp le_rfl
      calc
        N*c = D*(c*q) + r*c := by rw [hN]; ring
        _ ≤ D*(c*q) + D*k := Nat.add_le_add_left hx _
        _ = D*(c*q+k) := by ring
    · by_contra! h
      let j := (N*c) ⌈/⌉ D
      have hj : N*c≤D*j := (ceilDiv_le_iff_le_mul hD).mp (show (N*c) ⌈/⌉ D ≤ j from le_rfl)
      rw [hN, Nat.add_mul, show (D*q)*c = D*(c*q) by ring] at hj
      have hq : c*q≤j := by
        apply Nat.le_of_mul_le_mul_left _ hD
        omega
      have hk : k ≤ j-c*q := (bound _).mpr (by
        rw [Nat.mul_sub_left_distrib]
        omega)
      change j < c*q+k at h
      omega
  have hcD : c<D := by dsimp [D,c]; omega
  have htwo : D < 2*c := by dsimp [D,c]; omega
  have quot (j : ℕ) (hj : j<c) : (c*q+j)/c=q := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      have he : q.succ*c=c*q+c := by rw [Nat.succ_eq_add_one]; ring
      omega
    · apply (Nat.le_div_iff_mul_le hc).mpr
      rw [Nat.mul_comm q]
      omega
  have hdecomp : D*q = L*q+c*q := by rw [show D=L+c from rfl, Nat.add_mul]
  change N-((N*c) ⌈/⌉ D) ≤ (((N*c) ⌈/⌉ D)/c)*L ↔ r≤2 ∨ r+1=D
  rw [shift]
  by_cases hsmall : r≤2
  · have hkr : k=r := by
      have h₁ : k≤r := (bound r).mpr (by rw [Nat.mul_comm r c]; exact Nat.mul_le_mul_right r hcD.le)
      have h₂ : r≤k := by
        have hh := (bound k).mp (show k≤k from le_rfl)
        have hh' : r=0 ∨ r=1 ∨ r=2 := by omega
        rcases hh' with h | h | h
        · omega
        · rw [h,one_mul] at hh
          by_contra! hlt
          have hk0 : k=0 := by omega
          rw [hk0, mul_zero] at hh
          omega
        · rw [h] at hh
          by_contra! hlt
          have hu := Nat.mul_le_mul_left D (show k≤1 by omega)
          simp only [mul_one] at hu
          omega
      exact Nat.le_antisymm h₁ h₂
    rw [hkr, quot r (by dsimp [c]; omega)]
    constructor
    · exact fun _ => .inl hsmall
    · intro _
      rw [Nat.mul_comm q L]
      omega
  · by_cases hlast : r+1=D
    · have hkc : k=c := by
        have hup : k≤c := (bound c).mpr (Nat.mul_le_mul_right c hr.le)
        have hlow : c≤k := by
          by_contra! hh
          have hu := Nat.mul_le_mul_left D (show k≤c-1 by omega)
          have hv := (bound k).mp le_rfl
          have hshape : D*(c-1)=D*c-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hd_le : D≤D*c := by
            simpa only [mul_one] using Nat.mul_le_mul_left D (show 1≤c by omega)
          have hhx : r*c+c=D*c := by
            calc
              _ = (r+1)*c := by ring
              _ = _ := congrArg (·*c) hlast
          omega
        exact Nat.le_antisymm hup hlow
      rw [hkc, show c*q+c=c*(q+1) by ring, Nat.mul_div_cancel_left _ hc]
      constructor
      · exact fun _ => .inr hlast
      · intro _
        have he : (q+1)*L=q*L+L := by ring
        have he' : c*(q+1)=c*q+c := by ring
        have hcq : q*L=L*q := by ring
        omega
    · have hx : D ≤ r*L := by
        have h3 := Nat.mul_le_mul_right L (show 3≤r by omega)
        dsimp [D,c]
        omega
      have hy : D ≤ (D-r)*c := by
        have h2 := Nat.mul_le_mul_right c (show 2≤D-r by omega)
        omega
      have hkr : k<r := by
        have hh : r*c≤D*(r-1) := by
          have hshape : D*(r-1)=D*r-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hsplit : D*r=r*L+r*c := by dsimp [D]; ring
          omega
        have ht := (bound _).mpr hh
        omega
      have hkc : k<c := by
        have hh : r*c≤D*(c-1) := by
          have hshape : D*(c-1)=D*c-D := by rw [Nat.mul_sub_left_distrib,mul_one]
          have hsplit : (D-r)*c=D*c-r*c := Nat.sub_mul ..
          omega
        have ht := (bound _).mpr hh
        omega
      rw [quot k hkc,Nat.mul_comm q L]
      omega

#print axioms matching_residue_generic_next
end RectangularH3.EarlyTransport46
