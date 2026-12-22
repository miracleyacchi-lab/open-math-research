import OddShortTailAllocation2159
import OddShortTailBudget2159
import ThirdPurePlanOfGroupedNext
import OuterShiftBudget2033
namespace RectangularH3.EarlyTransport46.OddShortTail2159
open scoped BigOperators

theorem grid_odd_short_tail2159 {h e m : ℕ} (hh : 2≤h) (he : 1≤e) (hm : h+1≤m) :
    GridSpan (h*4+e) (2*m+1) (2*m+(h*4+e)) ((h*4+e)*m+(3*h+e)) := by
  let a := h*4+e
  let G := Ix h e
  let E (g : G) := 2*m+a-(M m g+M m ((finRotate a).symm g))
  let K (g : G) := 2*m+1-M m g
  let Q := quota hh he m
  have hR : (∑ i : G,M m i)=a*m+(3*h+e) := by
    simp only [G,M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,totalU,Ix,a]
  have hE (g : G) : 7≤E g := by
    dsimp only [E,M,a]
    have h₁ := U_le g
    have h₂ := U_le ((finRotate (h*4+e)).symm g)
    omega
  have hK (g : G) : m≤K g := by dsimp [K,M]; have := U_le g; omega
  let plan := purePlans98_of_grouped_next D (alloc hh he m) (M m) Q Fin.val
    (fun i g => i≠g ∧ finRotate a i≠g) (alloc_row hh he hm) (alloc_col hh he)
    (alloc_chunks hh he hm) (alloc_legal hh he)
  apply grid_of_canonical_pure_physical_plan101 (by dsimp [a]; omega : 3≤a) (M m)
    (roster_of_count102 (M m) hR) D Q Fin.val plan
  · intro g
    unfold M
    have := U_le g
    omega
  · intro g
    have ht := hE g
    change M m g+M m ((finRotate a).symm g)<2*m+a
    dsimp only [E] at ht
    omega
  · intro g
    unfold M
    have hp := pairmed hh he g
    change 1≤U g+U ((finRotate a).symm g) at hp
    omega
  · intro i
    have hp := pairmed hh he (finRotate a i)
    change 1≤U (finRotate a i)+U ((finRotate a).symm (finRotate a i)) at hp
    rw [Equiv.symm_apply_apply] at hp
    change 2*m+1-(m+U (finRotate a i))+(U i+U (finRotate a i)-1)=m+U i
    have := U_le (finRotate a i)
    omega
  · intro g j
    change 2*j.val+1≤E g
    have := hE g
    have := j.isLt
    omega
  · intro g
    change (∑ j : Fin 2,((j.val+1)*((Q j g+E g-1)/E g)))≤K g
    obtain ⟨j,q,hq,hQ⟩ := quota_single hh he hm g
    have ht := hE g
    have hk := hK g
    have hb := slot_bound (by omega : 3≤m) ht hq
    have hz : (E g-1)/E g=0 := Nat.div_eq_of_lt (by omega)
    have hj : j=0 ∨ j=1 := by
      have hl := j.isLt
      by_cases hh' : j.val=0
      · exact Or.inl (Fin.ext hh')
      · exact Or.inr (Fin.ext (by change j.val=1; omega))
    rw [Fin.sum_univ_two]
    rcases hj with rfl|rfl
    · have h0 : Q 0 g=q := (hQ 0).trans (if_pos rfl)
      have h1 : Q 1 g=0 := (hQ 1).trans (if_neg (by decide))
      rw [h0,h1]
      simp only [Fin.val_zero,Fin.val_one,zero_add,one_mul]
      rw [hz]
      omega
    · have h0 : Q 0 g=0 := (hQ 0).trans (if_neg (by decide))
      have h1 : Q 1 g=q := (hQ 1).trans (if_pos rfl)
      rw [h0,h1]
      simp only [Fin.val_zero,Fin.val_one,zero_add,one_mul]
      rw [hz]
      omega
  · intro g
    rw [hR,Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,zero_mul,one_mul,zero_add]
    let V := U ((finRotate a).symm g)
    have hb := demand_bound hh he hm (U_le g) (U_le ((finRotate a).symm g)) (pairmed hh he g)
    have hl : (if U g=0 then ((m+h:ℕ):ℤ) else if V=0 then ((m+1-h:ℕ):ℤ) else 0)≤(Q 1 g:ℤ) := by
      split_ifs with hu hv
      · have hz : Z h g.val := by
          by_contra hn
          simp [U,hn] at hu
        have heq : Q 1 g=m+1+h := by simpa using quota_zero (m:=m) hh he g hz 1
        rw [heq]
        omega
      · have hp : Z h ((finRotate a).symm g).val := by
          by_contra hn
          change U ((finRotate a).symm g)=0 at hv
          rw [show U ((finRotate a).symm g)=1 from if_neg hn] at hv
          omega
        have ho := (prevzero hh he g).1 hp
        have heq : Q 1 g=m+1-h := quota_one hh he g ho
        rw [heq]
      · exact Int.natCast_nonneg _
    have hcast : (((2*m+1-M m g)*E g : ℕ):ℤ)-((a*m+(3*h+e)-M m g-M m ((finRotate a).symm g):ℕ):ℤ)≤(if U g=0 then ((m+h:ℕ):ℤ) else if V=0 then ((m+1-h:ℕ):ℤ) else 0) := by simpa only [E,M,V,a] using hb
    exact hcast.trans hl
#print axioms grid_odd_short_tail2159
end RectangularH3.EarlyTransport46.OddShortTail2159
