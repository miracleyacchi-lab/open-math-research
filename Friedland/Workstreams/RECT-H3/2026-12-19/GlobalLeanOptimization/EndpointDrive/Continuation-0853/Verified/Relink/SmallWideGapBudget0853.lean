import PlateauEndpoint
import Mathlib.Data.Nat.Find

namespace RectangularH3

/-- A single integer contact-gap budget for firstAxes, smallWide, and
largeFirst in the non-small-deficit long-side region. No width enumeration.
The predecessor is strictly below E, including the strict non-equality branch. -/
theorem long_side_minimal_gap_budget0853 {a b c : ℕ}
    (hs : Strict a b c) (hc : L a b<c) (he : 3*b<deficit a b c) :
    ∃ t, 2≤t ∧ t≤(a+1)/2 ∧ (2*(L a b+1)≤3*b → 3≤t) ∧
      (t-1)*(L a b-(t-1)+1)<deficit a b c ∧
      deficit a b c≤t*(L a b-t+1) ∧
      2*deficit a b c<a*b := by
  have ha := hs.first
  have hab := hs.ordered₁
  let E:=deficit a b c
  let R:=expected a b c
  let k:=(a+1)/2
  have hR := expected_pos_lt_product hs
  have hL : 0<L a b := by unfold L; omega
  have hEc : E*c≤R*L a b :=
    ((critical_plateau (by omega : 2≤a+b) hR.1 hR.2.le
      (by omega : 0<L a b+c)).mp rfl).2
  have hEpos : 0<E := by dsimp [E]; omega
  have hEl : E*L a b<E*c := Nat.mul_lt_mul_of_pos_left hc hEpos
  have hEr : E<R := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hEl hEc)
  have hErsum : E+R=a*b := by dsimp [E,R,deficit]; omega
  have hE2 : 2*E<a*b := by omega
  have hk2 : a≤2*k := by dsimp [k]; omega
  have hkb : a*b≤2*(k*b) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right b hk2
  have hEk : E≤k*b := by omega
  have hbL : b≤L a b-k+1 := by unfold L; dsimp [k]; omega
  have hkWitness : E≤k*(L a b-k+1) :=
    hEk.trans (Nat.mul_le_mul_left k hbL)
  have hex : ∃ t : ℕ, E≤t*(L a b-t+1) := ⟨k,hkWitness⟩
  let t:=Nat.find hex
  have ht : t≤k := Nat.find_min' hex hkWitness
  have htE : E≤t*(L a b-t+1) := Nat.find_spec hex
  have ht2 : 2≤t := by
    by_contra! hn
    have H : t*(L a b-t+1)≤1*(L a b+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have H' : L a b+1≤3*b := by unfold L; omega
    rw [Nat.one_mul] at H
    dsimp [E] at htE
    omega
  have ht3 (hwide : 2*(L a b+1)≤3*b) : 3≤t := by
    by_contra! hn
    have H : t*(L a b-t+1)≤2*(L a b+1) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp [E] at htE
    omega
  have hprev : (t-1)*(L a b-(t-1)+1)<E :=
    Nat.lt_of_not_ge (Nat.find_min hex (show t-1<t by omega))
  exact ⟨t,ht2,ht,ht3,hprev,htE,hE2⟩

/-- Exact smallWide specialization: only t=3,...,12, with the tighter
ceil(a/2) bound retained. -/
theorem small_wide_minimal_gap_budget0853 {a b c : ℕ}
    (hs : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 65≤b)
    (hc : L a b<c) (he : 3*b<deficit a b c) :
    ∃ t, 3≤t ∧ t≤(a+1)/2 ∧ t≤12 ∧
      (t-1)*(L a b-(t-1)+1)<deficit a b c ∧
      deficit a b c≤t*(L a b-t+1) ∧
      2*deficit a b c<a*b := by
  obtain ⟨t,_,ht,hw,hlo,hhi,hE⟩ := long_side_minimal_gap_budget0853 hs hc he
  exact ⟨t,hw (by unfold L; omega),ht,by omega,hlo,hhi,hE⟩

#print axioms long_side_minimal_gap_budget0853
#print axioms small_wide_minimal_gap_budget0853
end RectangularH3
