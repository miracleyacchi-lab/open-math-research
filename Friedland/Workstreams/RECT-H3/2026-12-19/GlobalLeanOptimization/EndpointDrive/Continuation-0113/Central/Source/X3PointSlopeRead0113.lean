import CentralCorner0005
import X3Slope0113

namespace RectangularH3.V21Windows

open scoped Nat

/-- Strict rather than weak left edge of the actual ceiling rank. -/
theorem x3_actual_ceiling_strict0113 {a b t : ℕ} (ha : 25≤a) (hab : a≤b) :
    ((centralRank a b t : ℤ)-1)*(centralDenom a b t : ℤ) <
      (centralNumer a b t : ℤ) := by
  have hL : 0<sideL a b := by unfold sideL; omega
  have hD : 0<centralDenom a b t := by unfold centralDenom; omega
  have hN : 0<centralNumer a b t := by
    unfold centralNumer
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hC (x : ℕ) := Nat.ceilDiv_le_iff_le_mul (b:=centralNumer a b t) (c:=x) hD
  have hR : 0<centralRank a b t := by
    by_contra hbad
    have hz : centralRank a b t=0 := by omega
    have hb := (hC 0).mp (show centralNumer a b t ⌈/⌉ centralDenom a b t≤0 from by
      change centralRank a b t≤0
      omega)
    omega
  have hn : (centralRank a b t-1)*centralDenom a b t < centralNumer a b t := by
    by_contra! hn
    rw [Nat.mul_comm] at hn
    have hr := (hC (centralRank a b t-1)).mpr hn
    change centralRank a b t≤centralRank a b t-1 at hr
    omega
  have hni : (((centralRank a b t-1)*centralDenom a b t : ℕ):ℤ) <
      (centralNumer a b t : ℤ) := by exact_mod_cast hn
  rwa [Int.natCast_mul,Int.natCast_sub (by omega : 1≤centralRank a b t)] at hni

theorem x3_actual_balanced_slope0113 {a B b t U : ℕ} (i : ℤ)
    (ha : 25≤a) (hB : a≤B) (hBb : B≤b) (htU : t≤U) (hdiag : t+8≤a+b) :
    let R := centralRank a b t
    let m : ℤ := ((R/a : ℕ):ℤ)
    let h : ℤ := ((R%a : ℕ):ℤ)
    let d := 2*m-(b:ℤ)+floorJump0027 a h i+floorJump0027 a h (i+1)
    let GN : ℤ := ((B*max 6 (sideL a B-U):ℕ):ℤ)
    let GD : ℤ := ((2*sideL a B+min U (sideL a B-6):ℕ):ℤ)
    (a:ℤ)*GN-3*GD < (m-2*d+3)*((a:ℤ)*GD) := by
  dsimp only
  let L := sideL a b
  let LB := sideL a B
  have hL : (L:ℤ)=(a:ℤ)+b-2 := by
    unfold L sideL
    have hl : 2≤a+b := by omega
    rw [Int.natCast_sub hl,Int.natCast_add] <;> rfl
  have hLB : (LB:ℤ)=(a:ℤ)+B-2 := by
    unfold LB sideL
    have hl : 2≤a+B := by omega
    rw [Int.natCast_sub hl,Int.natCast_add] <;> rfl
  have hLB6 : 6≤LB := by unfold LB sideL; omega
  have hcast_max : ((max 6 (LB-U):ℕ):ℤ)=max 6 ((LB:ℤ)-U) := by
    by_cases hx : U≤LB
    · rw [Nat.cast_max,Int.natCast_sub hx] <;> rfl
    · have he : LB-U=0 := by omega
      have he' : (LB:ℤ)-U≤6 := by omega
      rw [he,max_eq_left he'] <;> rfl
  have hcast_min : ((min U (LB-6):ℕ):ℤ)=min (U:ℤ) ((LB:ℤ)-6) := by
    rw [Nat.cast_min,Int.natCast_sub hLB6] <;> rfl
  have hg := x3_G_lower0113 (a:=(a:ℤ)) (B:=(B:ℤ)) (b:=(b:ℤ)) (T:=(t:ℤ)) (U:=(U:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hL,← hLB,← hcast_min,← hcast_max] at hg
  let r := centralRank a b t
  let m : ℤ := ((r/a:ℕ):ℤ)
  let h : ℤ := ((r%a:ℕ):ℤ)
  have hr : (r:ℤ)=(a:ℤ)*m+h := by
    exact_mod_cast (show r=a*(r/a)+r%a by
      rw [Nat.add_comm]
      exact (Nat.mod_add_div r a).symm)
  have hh : h<(a:ℤ) := by
    exact_mod_cast (Nat.mod_lt r (by omega : 0<a))
  have hw := x3_adjacent_width_bound0113 (a:=(a:ℤ)) (b:=(b:ℤ)) (m:=m) (h:=h) (i:=i) (by omega)
  rw [← hr] at hw
  have hceil := x3_actual_ceiling_strict0113 (a:=a) (b:=b) (t:=t) ha (hB.trans hBb)
  simp only [centralDenom,centralNumer,Int.natCast_mul,Int.natCast_add] at hceil
  apply x3_slope_at_rank0113 (L:=(L:ℤ)) (t:=(t:ℤ)) (R:=(r:ℤ)) (m:=m) (h:=h)
  · unfold L sideL; omega
  · unfold LB sideL at hLB6; omega
  · exact hr
  · exact hh
  · exact hw
  · exact hceil
  · push_cast
    exact hg
  · omega

#print axioms x3_actual_ceiling_strict0113
#print axioms x3_actual_balanced_slope0113
end RectangularH3.V21Windows
