import ResearchVerification.Friedland.TripleSecantPolynomialChart
import ResearchVerification.Friedland.ScalarRadialIncidence

/-! Actual projective direction charts with zero, one, or two
independent secant equations. The free parameter types have
cardinalities 2, 1 and 0. The equations are the literal scalar
contractions with the actual secant vectors. -/

namespace ResearchVerification.Friedland.TripleDirectionCharts

open MvPolynomial
open scoped BigOperators

abbrev Vec := Fin 3 → ℂ

def dot (L x : Vec) : ℂ := ∑ k,L k*x k

def cross (L M : Vec) : Vec :=
  ![L 1*M 2-L 2*M 1,L 2*M 0-L 0*M 2,L 0*M 1-L 1*M 0]

abbrev FreeZero (i : Fin 3) := {k : Fin 3 // k ≠ i}
abbrev FreeOne (i j : Fin 3) := {k : Fin 3 // k ≠ i ∧ k ≠ j}

noncomputable def zeroChart (i : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeZero i) ℂ :=
  if h : k ≠ i then X ⟨k,h⟩ else 1

noncomputable def oneBase (i j : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeOne i j) ℂ :=
  if h : k ≠ i ∧ k ≠ j then X ⟨k,h⟩ else if k=i then 1 else 0

noncomputable def oneChart (L : Vec) (i j : Fin 3) (k : Fin 3) :
    MvPolynomial (FreeOne i j) ℂ :=
  if k=j then C (-(L j)⁻¹)*(∑ l,C (L l)*oneBase i j l)
  else oneBase i j k

noncomputable def twoChart (L M : Vec) (k l : Fin 3) :
    MvPolynomial (Fin 0) ℂ :=
  C (cross L M l/cross L M k)

theorem zero_card (i : Fin 3) : Fintype.card (FreeZero i)=2 := by
  change Fintype.card {k : Fin 3 // k ≠ i}=2
  rw [Fintype.card_subtype_compl (fun k : Fin 3 => k=i),
    Fintype.card_subtype_eq,Fintype.card_fin]

theorem one_card (i j : Fin 3) (h : i ≠ j) :
    Fintype.card (FreeOne i j)=1 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem zero_covers (x : Vec) (hx : x ≠ 0) :
    ∃ i : Fin 3, ∃ u : FreeZero i → ℂ, x i ≠ 0 ∧
      ∀ k,eval u (zeroChart i k)=x k/x i := by
  have H : ∃ i,x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := H
  refine ⟨i,fun k => x k.val/x i,hi,?_⟩
  intro k
  by_cases hk : k=i
  · subst k
    simp [zeroChart,hi]
  · simp [zeroChart,hk]

theorem normalized_dot (L x : Vec) (i : Fin 3) (h : dot L x=0) :
    dot L (fun k => x k/x i)=0 := by
  unfold dot at *
  have H : (∑ k,L k*(x k/x i))=(∑ k,L k*x k)/x i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [H,h,zero_div]

theorem one_pivot (L x : Vec) (hL : L ≠ 0) (h : dot L x=0)
    (i : Fin 3) (hi : x i ≠ 0) :
    ∃ j : Fin 3,j ≠ i ∧ L j ≠ 0 := by
  classical
  by_contra! H
  have hprod : L i*x i=0 := by
    have hs : (∑ k,L k*x k)=L i*x i := by
      apply Finset.sum_eq_single i
      · intro k _ hk
        rw [H k hk,zero_mul]
      · simp
    exact hs.symm.trans h
  have hz : L i=0 := (mul_eq_zero.mp hprod).resolve_right hi
  apply hL
  funext k
  change L k=0
  by_cases hk : k=i
  · rwa [hk]
  · exact H k hk

theorem one_covers (L x : Vec) (hL : L ≠ 0) (hx : x ≠ 0)
    (h : dot L x=0) :
    ∃ (i j : Fin 3), ∃ u : FreeOne i j → ℂ,
      x i ≠ 0 ∧ i ≠ j ∧ L j ≠ 0 ∧
      ∀ k,eval u (oneChart L i j k)=x k/x i := by
  obtain ⟨i,_,hi,_⟩ := zero_covers x hx
  obtain ⟨j,hji,hLj⟩ := one_pivot L x hL h i hi
  let u : FreeOne i j → ℂ := fun k => x k.val/x i
  have hbase (k : Fin 3) :
      eval u (oneBase i j k)=if k=j then 0 else x k/x i := by
    by_cases hk : k=i
    · subst k
      simp [oneBase,Ne.symm hji,hi]
    · by_cases hj : k=j
      · subst k
        simp [oneBase,hji]
      · simp [oneBase,hk,hj,u]
  have hd := normalized_dot L x i h
  have hsplit : (∑ l,L l*(x l/x i))=
      (x j/x i)*L j+∑ l,L l*(if l=j then 0 else x l/x i) := by
    have hs : (∑ l : Fin 3,if l=j then (x l/x i)*L l else 0)=(x j/x i)*L j := by
      simp
    rw [← hs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l=j <;> simp [hl,mul_comm]
  change (∑ l,L l*(x l/x i))=0 at hd
  have he : -(∑ l,L l*(if l=j then 0 else x l/x i))=(x j/x i)*L j := by
    rw [hd] at hsplit
    linear_combination hsplit
  refine ⟨i,j,u,hi,Ne.symm hji,hLj,?_⟩
  intro k
  by_cases hk : k=j
  · subst k
    simp only [oneChart,if_true,map_mul,eval_C,map_sum,hbase]
    have H : -(L j)⁻¹*(∑ l,L l*(if l=j then 0 else x l/x i)) =
        ((-∑ l,L l*(if l=j then 0 else x l/x i)))/(L j) := by ring
    rw [H]
    exact (div_eq_iff hLj).mpr he
  · simp [oneChart,hk,hbase]

/-- The two-kernel vector identity is Cramer's rule without division. -/
theorem cross_proportional (L M x : Vec) (hL : dot L x=0)
    (hM : dot M x=0) (k l : Fin 3) :
    cross L M k*x l=cross L M l*x k := by
  simp only [dot,Fin.sum_univ_three] at hL hM
  fin_cases k <;> fin_cases l
  · rfl
  · change (L 1*M 2-L 2*M 1)*x 1=(L 2*M 0-L 0*M 2)*x 0
    linear_combination M 2*hL-L 2*hM
  · change (L 1*M 2-L 2*M 1)*x 2=(L 0*M 1-L 1*M 0)*x 0
    linear_combination L 1*hM-M 1*hL
  · change (L 2*M 0-L 0*M 2)*x 0=(L 1*M 2-L 2*M 1)*x 1
    linear_combination L 2*hM-M 2*hL
  · rfl
  · change (L 2*M 0-L 0*M 2)*x 2=(L 0*M 1-L 1*M 0)*x 1
    linear_combination M 0*hL-L 0*hM
  · change (L 0*M 1-L 1*M 0)*x 0=(L 1*M 2-L 2*M 1)*x 2
    linear_combination M 1*hL-L 1*hM
  · change (L 0*M 1-L 1*M 0)*x 1=(L 2*M 0-L 0*M 2)*x 2
    linear_combination L 0*hM-M 0*hL
  · rfl

theorem two_covers (L M x : Vec) (hcross : cross L M ≠ 0)
    (hx : x ≠ 0) (hL : dot L x=0) (hM : dot M x=0) :
    ∃ k : Fin 3, x k ≠ 0 ∧ cross L M k ≠ 0 ∧
      ∀ l,eval (fun i : Fin 0 => Fin.elim0 i) (twoChart L M k l)=x l/x k := by
  obtain ⟨k,_,hk,_⟩ := zero_covers (cross L M) hcross
  have hxk : x k ≠ 0 := by
    intro H
    apply hx
    funext l
    have he := cross_proportional L M x hL hM k l
    rw [H,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  refine ⟨k,hxk,hk,?_⟩
  intro l
  simp only [twoChart,eval_C]
  apply (div_eq_div_iff hk hxk).mpr
  simpa only [mul_comm (x l) (cross L M k)] using
    (cross_proportional L M x hL hM k l).symm

/-- Two distinct projective vectors in a simultaneous kernel of
two independent line equations cannot occur. -/
theorem same_direction (L M x y : Vec) (hcross : cross L M ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hxL : dot L x=0) (hxM : dot M x=0)
    (hyL : dot L y=0) (hyM : dot M y=0) :
    ∃ c : ℂ,c ≠ 0 ∧ x=fun l => c*y l := by
  obtain ⟨k,_,hk,_⟩ := zero_covers (cross L M) hcross
  have nz (z : Vec) (hz : z ≠ 0) (h₁ : dot L z=0) (h₂ : dot M z=0) :
      z k ≠ 0 := by
    intro H
    apply hz
    funext l
    have he := cross_proportional L M z h₁ h₂ k l
    rw [H,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  have hxk := nz x hx hxL hxM
  have hyk := nz y hy hyL hyM
  refine ⟨x k/y k,div_ne_zero hxk hyk,?_⟩
  funext l
  have hx' := cross_proportional L M x hxL hxM k l
  have hy' := cross_proportional L M y hyL hyM k l
  apply mul_left_cancel₀ hk
  rw [hx']
  calc
    _ = (x k/y k)*(cross L M l*y k) := by field_simp [hyk]
    _ = _ := by rw [← hy']; ring

#print axioms zero_covers
#print axioms one_covers
#print axioms two_covers
#print axioms same_direction

end ResearchVerification.Friedland.TripleDirectionCharts
