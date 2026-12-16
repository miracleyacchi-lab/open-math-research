import PencilWideGlobal
import MatchingSliceBudget

namespace RectangularH3.ShortPencil.Wide
open scoped Nat

theorem grid_odd {a b n r t : ℕ} (ht : 3≤t) (ho : t%2=1) (ha : t≤a) (hab : a≤b)
    (hmark : n*t≤r) (hB : 2*(a*b)≤2*r+t*L a b) :
    GridSpan a b (2*n) r := by
  let s := t/2
  let d := a-t
  let m := (b-a)/2
  let k := (b-a)%2
  have he : 2*s+1=t := by dsimp [s]; omega
  have hA : 2*s+1+d=a := by dsimp [d]; omega
  have hB' : 2*s+1+d+(2*m+k)=b := by dsimp [m,k]; omega
  have hk : k≤1 := by dsimp [k]; omega
  have hpos : 0<s := by dsimp [s]; omega
  have cost : 2*(need s d m k + t)+t*L a b = 2*(a*b)+k := by
    have hL : L a b=2*s+d+(2*s+d)+(2*m+k) := by unfold L; omega
    rw [hL,← he,← hA,← hB']
    unfold need
    ring
  have hcost : need s d m k ≤ r - (2*s+1) := by omega
  simpa only [hA,show a+(2*m+k)=b by omega] using
    grid hpos (n:=n) (by rwa [he]) hcost

theorem grid_budget {a b n r t : ℕ} (hn : 0<n) (ht : 3≤t) (ha : t≤a) (hab : a≤b)
    (hmark : n*t≤r) (hB : 2*(a*b)≤2*r+t*L a b) :
    GridSpan a b (2*n) r := by
  by_cases ho : t%2=1
  · exact grid_odd ht ho ha hab hmark hB
  have h2 : t=2*(t/2) := by omega
  apply Boundary.Matching.grid_of_matching_budget (t:=t/2) (by omega)
    (by omega) (by omega) (by omega)
  · calc
      2*n*(t/2) = n*(2*(t/2)) := by ring
      _ ≤ r := by rwa [←h2]
  · have he : t*L a b=2*(t/2*L a b) := by rw [←Nat.mul_assoc,←h2]
    omega

/-- For strict dimensions and an even third axis, the doubled owner count
always fits when the owner slots fit. -/
theorem capacity {a b n t : ℕ} (hs : Strict a b (2*n))
    (hmark : n*t ≤ expected a b (2*n)) : t ≤ a := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have he : expected a b (2*n) ≤ n*a := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0<a+b+2*n-2)).mpr
    calc
      a*b*(2*n) = (2*b)*(n*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hmark.trans he) (by omega)

/-- No ratio, shortness, parity of owner count, or minimum-width gate:
even c and c/2 dividing the official rank suffice. -/
theorem grid_divisible {a b n : ℕ} (hs : Strict a b (2*n))
    (hd : n ∣ expected a b (2*n)) : GridSpan a b (2*n) (expected a b (2*n)) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hu := hs.upper
  obtain ⟨t,ht⟩ := hd
  have hn : 0<n := by omega
  have hL : L a b+2=a+b := by unfold L; omega
  have hD : a+b+2*n-2=L a b+2*n := by omega
  have hR : a*b*(2*n) ≤ (a+b+2*n-2)*(n*t) :=
    (ceilDiv_le_iff_le_mul (by omega : 0<a+b+2*n-2)).mp ht.le
  have hB : 2*(a*b) ≤ 2*(n*t)+t*L a b := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*(2*(a*b)) = a*b*(2*n) := by ring
      _ ≤ _ := hR
      _ = n*(2*(n*t)+t*L a b) := by rw [hD]; ring
  have hu' : Upper a b+L a b+1=a*b := by
    unfold Upper
    have he : ((a-1)+1)*((b-1)+1)=a*b :=
      by rw [show a-1+1=a by omega, show b-1+1=b by omega]
    rw [←he, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have h3 : 3≤t := by
    by_contra! ht'
    have hnt := Nat.mul_le_mul_left n (show t≤2 by omega)
    have htl := Nat.mul_le_mul_right (L a b) (show t≤2 by omega)
    omega
  rw [ht]
  exact grid_budget hn h3 (capacity hs ht.ge) hb le_rfl hB

#print axioms grid_odd
#print axioms grid_budget
#print axioms grid_divisible
end RectangularH3.ShortPencil.Wide
