import ShortPlateau
import BalancedEdges

/-!
# Exact arithmetic of the two-width short-axis repair

The floor-degree rows have at most a−1 missing strips. A row has
a−1 only in the hard branch; then there are strictly more donors
than low recipients and the local degrees satisfy the stated quotas.
This module does not assert that the requisite geometric repair has
already been constructed.
-/
namespace RectangularH3.ShortPlateau

def lowDeg (a r : ℕ) := 2*r/a
def highCount (a r : ℕ) := (2*r)%a

theorem twice_labels (a r : ℕ) :
    a*lowDeg a r+highCount a r=2*r := Nat.div_add_mod _ _

theorem short_critical_positive_margin {a b u : ℕ} (hu : u+2<a) :
    (a : ℤ)*(2*(b : ℤ)-(D a u : ℤ)) < 4*(expected a b (b+u) : ℤ) := by
  have hW := (expected_le_iff a b u _ hu).1 (le_refl _)
  have hs := pos_of_mul_pos_right (lt_of_lt_of_le (weight_pos hu) hW) (width_pos hu).le
  unfold slope at hs
  linarith only [hs]

theorem degree_margin {a b u : ℕ} (hu : u+2<a) :
    a*(b+(b+u)-a+2) < 4*expected a b (b+u) ∨ b+(b+u)<a := by
  by_cases h : a ≤ b+(b+u)
  · left
    have hh := short_critical_positive_margin (b:=b) hu
    have hD : (D a u : ℤ) = (a : ℤ)-u-2 := by unfold D; omega
    rw [hD] at hh
    have he : ((b+(b+u)-a+2 : ℕ):ℤ)=2*(b:ℤ)+u-a+2 := by
      push_cast [Nat.cast_sub h]
      ring
    have hx : ((a*(b+(b+u)-a+2) : ℕ):ℤ) < ((4*expected a b (b+u) : ℕ):ℤ) := by
      push_cast
      rw [he]
      convert hh using 1 <;> ring
    exact_mod_cast hx
  · exact Or.inr (by omega)

theorem two_rows_dichotomy {a b u : ℕ} (he : a ≤ b) (hu : u+2<a) :
    let r := expected a b (b+u)
    let k := lowDeg a r
    let h := highCount a r
    b+(b+u) ≤ 2*k+a-2 ∨
      (b+(b+u)=2*k+a-1 ∧ a<2*h ∧ k<b ∧ b≤2*k) := by
  dsimp only
  let r := expected a b (b+u)
  let k := lowDeg a r
  let h := highCount a r
  change b+(b+u) ≤ 2*k+a-2 ∨ _
  have hp : 0 < a := by omega
  have hh : h < a := Nat.mod_lt _ hp
  have hr : a*k+h=2*r := twice_labels a r
  have hm : a*(b+(b+u)-a+2)<4*r := (degree_margin hu).resolve_right (by omega)
  have hSum : b+(b+u) ≤ 2*k+a-1 := by
    by_contra! hn
    have ht : 2*k+2 ≤ b+(b+u)-a+2 := by omega
    have hA := Nat.mul_le_mul_left a ht
    have heq : a*(2*k+2) = 2*(a*k)+2*a := by ring
    rw [heq] at hA
    omega
  by_cases ht : b+(b+u) ≤ 2*k+a-2
  · exact Or.inl ht
  · right
    have heq : b+(b+u)=2*k+a-1 := by omega
    have hE : b+(b+u)-a+2=2*k+1 := by omega
    rw [hE, Nat.mul_add,Nat.mul_one] at hm
    have hx : a*(2*k)=2*(a*k) := by ring
    rw [hx] at hm
    exact ⟨heq,by omega,by omega,by omega⟩

theorem easy_strip_capacity {a b u k d : ℕ} (hgap : u+2<a)
    (hbase : b+(b+u) ≤ 2*k+a-2) (hdeg : k ≤ d) :
    (b-d)+(b+u-d) ≤ a-2 := by
  by_cases hbd : d≤b
  · omega
  · omega

theorem hard_quotas {a b u k h : ℕ} (hgap : u+2<a) (hb : 6≤b)
    (hab : a≤b) (hs : b+(b+u)=2*k+a-1) (hpos : 0<u) (hh : a<2*h) :
    4≤k ∧ a-h≤h ∧ k<b ∧ b≤2*k := by omega

#print axioms degree_margin
#print axioms two_rows_dichotomy
#print axioms easy_strip_capacity
#print axioms hard_quotas

end RectangularH3.ShortPlateau
