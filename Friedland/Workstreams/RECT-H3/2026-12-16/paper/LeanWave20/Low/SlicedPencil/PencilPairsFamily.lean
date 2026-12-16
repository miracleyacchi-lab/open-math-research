import PencilPairsGlobal
import Plateau

namespace RectangularH3.ShortPencil
open scoped Nat

/-- Two third-axis directions per group cost t actual owners, including
odd t, together with a(a−t) available other labels per receiver. -/
theorem grid_square {a n r t : ℕ} (ht : 3≤t) (ho : t%2=1) (ha : t≤a)
    (hmark : n*t≤r) (hB : a*a≤r+t*(a-1)) :
    GridSpan a a (2*n) r := by
  let s := t/2
  let d := a-t
  have he : 2*s+1=t := by dsimp [s]; omega
  have hA : 2*s+1+d=a := by dsimp [d]; omega
  have hpos : 0<s := by dsimp [s]; omega
  by_cases hn : n=0
  · subst n
    apply grid_of_complex
    exact ⟨0,0,0,fun _ => ⟨0,0,0,fun _ _ l => Fin.elim0 l⟩⟩
  have hT : t≤r := (Nat.le_mul_of_pos_left _ (by omega : 0<n)).trans hmark
  have hS : t+d=a := by dsimp [d]; omega
  have hEq : a*a=(d*a)+t*(a-1)+t := by
    calc
      a*a = (t+d)*a := by rw [hS]
      _ = _ := by
        have H : t*(a-1)+t = t*a := by
          calc
            t*(a-1)+t = t*(a-1)+t*1 := by rw [Nat.mul_one]
            _ = t*a := by rw [←Nat.mul_add,show a-1+1=a by omega]
        rw [Nat.add_assoc,H]
        ring
  have hext : d*(2*s+1+d)≤r-(2*s+1) := by
    rw [he,hS]
    omega
  simpa only [hA] using grid hpos (by rwa [he]) hext

/-- This is a literal replacement for the odd square initial seed at
a=13. No finite tangent search is needed. -/
theorem first_13_14 : GridSpan 13 13 14 (expected 13 13 14) :=
  grid_square (n:=7) (r:=63) (t:=9) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Perfect short formats at an arbitrary scale. For odd k their
pencil groups have a genuinely odd number of owners. -/
theorem perfect_short {k : ℕ} (hk : 0<k) (ho : k%2=1) :
    let a := 15*k
    let c := 20*k+2
    Strict a a c ∧ c<L a a ∧ GridSpan a a c (expected a a c) := by
  intro a c
  let n := 10*k+1
  let t := 9*k
  have ha : a=15*k := rfl
  have hc : c=2*n := by dsimp [c,n]; omega
  have hn : 0<n := by dsimp [n]; omega
  have ht : 3≤t := by dsimp [t]; omega
  have hot : t%2=1 := by dsimp [t]; omega
  have hta : t≤a := by dsimp [t,a]; omega
  have hDz : 0<a+a+c-2 := by dsimp [a,c]; omega
  have hD : a+a+c-2=50*k := by dsimp [a,c]; omega
  have hR : (a+a+c-2)*(n*t)=a*a*c := by rw [hD,ha,hc]; dsimp [t]; ring
  have hr : expected a a c=n*t := by
    unfold expected
    refine (ceil_eq_iff hDz (Nat.mul_pos hn (by omega))).mpr ⟨?_,hR.ge⟩
    rw [← hR]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.mul_pos hn (by omega : 0<t)) (by decide)) hDz
  have hB : a*a=n*t+t*(a-1) := by
    have ha' : a-1+1=a := by dsimp [a]; omega
    calc
      a*a = t*(n+a-1) := by
        have h1 : n+a-1=25*k := by dsimp [n,a]; omega
        rw [h1,ha]; dsimp [t]; ring
      _ = _ := by
        rw [show n+a-1=n+(a-1) by omega,Nat.mul_add,Nat.mul_comm t n]
  have hs : c<L a a := by dsimp [c,L,a]; omega
  have hup : c<(a-1)*(a-1) := by
    have hb : a-1≥14 := by dsimp [a]; omega
    have H := Nat.mul_le_mul_right (a-1) (show 2≤a-1 by omega)
    unfold L at hs
    omega
  refine ⟨⟨by omega,le_rfl,by dsimp [a,c]; omega,?_⟩,hs,?_⟩
  · exact hup
  rw [hr,hc]
  exact grid_square ht hot hta le_rfl hB.le

#print axioms grid_square
#print axioms first_13_14
#print axioms perfect_short
end RectangularH3.ShortPencil
