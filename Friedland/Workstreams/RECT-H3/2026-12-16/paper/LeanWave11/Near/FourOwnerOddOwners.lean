import FourOwnerOddCycle

namespace RectangularH3.FourOwner
open scoped BigOperators
noncomputable section
variable {a l : ℕ}
local instance instDecidableLow {k : Fin a} (ha : 4*l≤a) : Decidable (Low ha k) := Classical.propDecidable _

def oddBits (ha : 4*l≤a) (k : Fin a) : ℤ := by
  classical
  exact if k∈lowSet ha then 0 else 1

def oddOwners (ha : 4*l≤a) (m : ℤ) (k : Fin a) : ℤ :=
  m+oddBits ha k

theorem oddBits_low (ha : 4*l≤a) {k : Fin a} (hk : Low ha k) : oddBits ha k=0 := by
  classical
  unfold oddBits
  rw [if_pos ((lowSet_iff ha k).2 hk)]

theorem oddBits_high (ha : 4*l≤a) {k : Fin a} (hk : ¬ Low ha k) : oddBits ha k=1 := by
  classical
  unfold oddBits
  rw [if_neg ((lowSet_iff ha k).not.2 hk)]

theorem sum_odd_owners (ha : 4*l≤a) (m : ℤ) :
    (∑ k, oddOwners ha m k) = (a:ℤ)*m+(a:ℤ)-l := by
  classical
  have hB : (∑ k : Fin a, oddBits ha k)=(a:ℤ)-l := by
    unfold oddBits
    simp only [Finset.sum_ite,Finset.sum_const,smul_zero,zero_add,nsmul_eq_mul,mul_one]
    have had : (Finset.univ.filter (fun k : Fin a => k ∈ lowSet ha))=lowSet ha := by
      ext k
      simp
    have hev := Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ : Finset (Fin a))) (fun k => k∈lowSet ha)
    rw [had,lowSet_card,Finset.card_univ,Fintype.card_fin] at hev
    omega
  simp only [oddOwners,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hB]
  omega

theorem high_slots (ha : 4*l≤a) (i : Fin l) (j : Fin 4) (hj : j≠0) :
    ¬ Low ha (oddSlot ha i j) := by
  rintro ⟨k,hk⟩
  exact hj (slot_equal ha hk).2

theorem active_donor_capacity (ha : 4*l≤a) (m : ℤ) (i : Fin l) :
    let M := oddOwners ha m
    let b := 2*m+1
    (M (oddSlot ha i 1)+(M (finRotate a (oddSlot ha i 1)))-b=1) ∧
    (M (oddSlot ha i 2)+(M (finRotate a (oddSlot ha i 2)))-b=1) := by
  dsimp only
  rw [cycle_step ha (t:=(2:Fin 4)) (by decide),cycle_step ha (t:=(3:Fin 4)) (by decide)]
  unfold oddOwners
  rw [oddBits_high ha (high_slots ha i 1 (by decide)),
    oddBits_high ha (high_slots ha i 2 (by decide)),oddBits_high ha (high_slots ha i 3 (by decide))]
  constructor <;> ring

def oddExcess (ha : 4*l≤a) (m : ℤ) (g : Fin a) : ℤ :=
  let b := 2*m+1
  let c := 2*m+(a:ℤ)
  let h := (a:ℤ)-l
  let r := a*m+h
  let M := oddOwners ha m
  let prev := (finRotate a).symm g
  (b-M g)*(c-M g-M prev)-(r-M g-M prev)

theorem oddExcess_eval (ha : 4*l≤a) (m : ℤ) (g : Fin a) :
    oddExcess ha m g=oddDemand a m ((a:ℤ)-l)
      (oddBits ha ((finRotate a).symm g)) (oddBits ha g) := by
  unfold oddExcess oddDemand oddOwners
  ring

/-- All demands in the odd first-gap route, including the zero-demand
surplus high owners, are determined by actual cyclic positions. -/
theorem oddExcess_classify (ha : 4*l≤a) (hl : 1≤l) (hm : 0≤m) (g : Fin a) :
    let h := (a:ℤ)-l
    max 0 (oddExcess ha m g)=if Low ha g then m+l else if
      Low ha ((finRotate a).symm g) then max 0 (m-h+1) else 0 := by
  classical
  dsimp only
  rw [oddExcess_eval]
  by_cases h : Low ha g
  · rw [if_pos h,oddBits_low ha h,oddBits_high ha (no_low_after_low ha g h),low_after_high]
    have hc : (a:ℤ)-((a:ℤ)-l)=(l:ℤ) := by ring
    rw [hc,max_eq_right (by omega)]
  · rw [if_neg h,oddBits_high ha h]
    by_cases h' : Low ha ((finRotate a).symm g)
    · rw [if_pos h',oddBits_low ha h',high_after_low]
    · rw [if_neg h',oddBits_high ha h',high_after_high,max_eq_left]
      omega

#print axioms sum_odd_owners
#print axioms active_donor_capacity
#print axioms oddExcess_classify
end
end RectangularH3.FourOwner
