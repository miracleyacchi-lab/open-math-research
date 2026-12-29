import Avoid686
namespace RectangularH3.PaperPencil
open Module LinearMap Submodule MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000
theorem budget692 {a b c : ℕ} (ha:7≤a) (hb:a≤b) (hc:a+b-2+5≤c) :
    2*(a+b)<expected a b c := by
  have hb7 : 7≤b := by omega
  have lower : 7*(a+b)≤a*b+49 := by
    zify at ha hb7 ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb7)]
  have strict : 2*(a+b)*(a+b+c-2)<a*b*c := by
    have d : a+b+c-2+2=a+b+c := by omega
    by_cases big : 17≤a+b
    · have paid : 4*(a+b)≤a*b := by omega
      exact lt_of_lt_of_le (by nlinarith only [Nat.mul_lt_mul_of_pos_left (by omega : a+b+c-2<2*c) (by omega : 0<a+b)]) (Nat.mul_le_mul_right c paid)
    have dbl : 7*(a+b)≤2*(a*b) := by omega
    nlinarith only [Nat.mul_le_mul_right c dbl,Nat.mul_lt_mul_of_pos_left (by omega : 4*(a+b+c-2)<7*c) (by omega : 0<a+b)]
  rw [expected,Nat.ceilDiv_eq_add_pred_div,Nat.lt_div_iff_mul_lt (by omega)]
  omega

theorem twoDirections692 {a b c : ℕ} (ha:7≤a)(hb:a≤b)(hc:a+b-2+5≤c) :
    let r:=expected a b c
    Contact.Generic (fun z : PaperPairOnly2135 a b r→ℂ => ∀ (n:ℕ)
      (A:Fin n→Fin a→ℂ) (C:Fin n→Fin b→ℂ),
      (∀ (k:Fin r) (i j:Fin n),
        (∑x,A i x*z (.inl (k,x)))*(∑y,C j y*z (.inr (k,y)))=
        (∑x,A j x*z (.inl (k,x)))*(∑y,C i y*z (.inr (k,y)))) →
      A=0 ∨ C=0 ∨ ∃ v : Fin n→ℂ, v≠0 ∧ (∀ x,∃ d:ℂ,∀ i,A i x=d*v i) ∧
        (∀ y,∃ d:ℂ,∀ i,C i y=d*v i)) := by
  classical
  obtain ⟨q,nq,ok⟩:=Pair724.avoid (budget692 ha hb hc)
  refine ⟨q,nq,?_⟩
  intro z nz n A C minors
  have det(i j:Fin n)(x:Fin a)(y:Fin b) : A i x*C j y=A j x*C i y := by
    apply ok z nz (A i) (A j) (C j) (C i) _ x y
    intro k
    have e:=sub_eq_zero.mpr (minors k i j)
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib] at e
    convert e using 1
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    ring
  by_cases aa : A=0
  · exact .inl aa
  by_cases cc : C=0
  · exact .inr (.inl cc)
  obtain ⟨i,x,hx⟩ : ∃ i x,A i x≠0 := by by_contra! bad;exact aa (funext fun i=>funext (bad i))
  obtain ⟨j,y,hy⟩ : ∃ j y,C j y≠0 := by by_contra! bad;exact cc (funext fun i=>funext (bad i))
  have hi : C i y≠0 := by
    intro zero
    have h:=det i j x y
    rw [zero,mul_zero] at h
    exact mul_ne_zero hx hy h
  refine .inr (.inr ⟨fun t=>A t x,fun h=>hx (congrFun h i),?_,?_⟩)
  · intro l
    refine ⟨A i l/A i x,fun t=>?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hx]
    apply mul_right_cancel₀ hi
    calc
      _=A i x*(A t l*C i y) := by ring
      _=A i l*(A t x*C i y) := by rw [det t i l y,det t i x y];ring
      _=_ := by ring
  · intro l
    refine ⟨C i l/A i x,fun t=>?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm,mul_comm (C i l)]
    exact det i t x l
#print axioms twoDirections692
end
end RectangularH3.PaperPencil
