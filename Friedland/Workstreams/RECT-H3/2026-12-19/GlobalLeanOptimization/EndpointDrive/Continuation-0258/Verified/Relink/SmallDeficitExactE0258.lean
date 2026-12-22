import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107
open scoped Nat

/-- Exact complement of the official ceiling, with no change of rank. -/
theorem deficit_eq_floor0258 {a b c : Nat} (hs : Strict a b c) :
    deficit a b c=a*b*L a b/(L a b+c) := by
  let D := L a b+c
  let r := expected a b c
  have hR : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have hd : 0<D := by dsimp [D]; have := hs.ordered₂; omega
  have hDen : a+b+c-2=D := by
    change a+b+c-2=L a b+c
    unfold L
    have := hs.first
    omega
  have hc (s : Nat) : r≤s ↔ a*b*c≤D*s := by
    change a*b*c ⌈/⌉ (a+b+c-2)≤s ↔ _
    rw [hDen]
    exact _root_.ceilDiv_le_iff_le_mul hd
  have hsum : a*b*D = a*b*L a b+a*b*c := by dsimp [D]; ring
  have hmul : (a*b-r)*D+r*D=a*b*D := by rw [←Nat.add_mul]; congr 1; omega
  have hmul' : (a*b-r+1)*D+(r-1)*D=a*b*D := by
    rw [←Nat.add_mul]; congr 1; omega
  have hgood := (hc r).mp le_rfl
  have hbad : D*(r-1)<a*b*c := by
    apply Nat.lt_of_not_ge
    intro h
    have := (hc (r-1)).mpr h
    omega
  rw [Nat.mul_comm D r] at hgood
  rw [Nat.mul_comm D (r-1)] at hbad
  change a*b-r=a*b*L a b/D
  apply Nat.le_antisymm
  · apply (Nat.le_div_iff_mul_le hd).mpr
    omega
  · have hh : a*b*L a b/D < a*b-r+1 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega

theorem upper_offset0258 {a b : Nat} (ha : 4≤a) (hb : a≤b) :
    Upper a b + L a b + 1 = a*b ∧ 2*L a b + 2 < a*b := by
  have hA : a-1+1=a := by omega
  have hB : b-1+1=b := by omega
  have hA2 : a-2+2=a := by omega
  have hB2 : b-2+2=b := by omega
  have hu : a*b=(a-1)*(b-1)+(a-1)+(b-1)+1 := by
    conv_lhs => rw [←hA,←hB]
    ring
  have hd : a*b=(a-2)*(b-2)+2*(a-2)+2*(b-2)+4 := by
    conv_lhs => rw [←hA2,←hB2]
    ring
  have hp : 4≤(a-2)*(b-2) := Nat.mul_le_mul (by omega : 2≤a-2) (by omega : 2≤b-2)
  unfold Upper L
  omega

theorem strict_ceiling0258 {a b : Nat} (ha : 4≤a) (hb : a≤b) :
    Strict a b (Upper a b-1) := by
  obtain ⟨hu,hd⟩ := upper_offset0258 ha hb
  have hL : b+2≤L a b := by unfold L; omega
  exact ⟨ha,hb,by omega,by omega⟩

theorem deficit_at_strict_ceiling0258 {a b : Nat} (ha : 4≤a) (hb : a≤b) :
    deficit a b (Upper a b-1)=L a b := by
  obtain ⟨hu,hd⟩ := upper_offset0258 ha hb
  have hs := strict_ceiling0258 ha hb
  have hpos : 0<a*b-2 := by omega
  have hden : L a b+(Upper a b-1)=a*b-2 := by have := hs.ordered₂; omega
  rw [deficit_eq_floor0258 hs,hden]
  have hh : (a*b-2)*L a b=a*b*L a b-2*L a b := Nat.sub_mul _ _ _
  have hlow : L a b*(a*b-2)≤a*b*L a b := by rw [Nat.mul_comm (L a b),hh];omega
  have hhigh : a*b*L a b<(L a b+1)*(a*b-2) := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (L a b),hh]
    have hn : 2*L a b≤a*b*L a b := Nat.mul_le_mul_right _ (by omega)
    omega
  exact Nat.le_antisymm (by have := (Nat.div_lt_iff_lt_mul hpos).mpr hhigh; omega)
    ((Nat.le_div_iff_mul_le hpos).mpr hlow)

theorem deficit_strict_range0258 {a b c : Nat} (hs : Strict a b c) :
    L a b≤deficit a b c ∧ deficit a b c≤a*b*L a b/(L a b+(b+1)) := by
  obtain ⟨hu,hd⟩ := upper_offset0258 hs.first hs.ordered₁
  have hc := hs.upper
  have hb := hs.ordered₂
  have hD : 0<L a b+c := by omega
  have hDb : 0<L a b+(b+1) := by omega
  rw [deficit_eq_floor0258 hs]
  constructor
  · apply (Nat.le_div_iff_mul_le hD).mpr
    rw [Nat.mul_comm (L a b)]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.div_le_div_left (by omega) hDb

#print axioms deficit_eq_floor0258
#print axioms upper_offset0258
#print axioms strict_ceiling0258
#print axioms deficit_at_strict_ceiling0258
#print axioms deficit_strict_range0258
end RectangularH3.Backwards107
