import EvenDivisorTwoConditions1302
namespace RectangularH3.EvenDivisor
open scoped BigOperators

/-- The rank-two alternative in §6.160: if all values of two maps
are pointwise dependent and the first map has a genuine two-coordinate
minor then the second map is a scalar multiple of the first. -/
theorem pointwise_rank_two_proportional1405 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (F G : V →ₗ[ℂ] (Fin k→ℂ))
    (hd : ∀ x i j,F x i*G x j - F x j*G x i=0)
    (x y : V) (i j : Fin k) (h : F x i*F y j-F x j*F y i≠0) :
    ∃ c : ℂ,G=c • F := by
  let δ:=F x i*F y j-F x j*F y i
  have hδ : δ≠0 := h
  let X:= (F y j/δ) • x - (F x j/δ) • y
  let Y:= (F x i/δ) • y - (F y i/δ) • x
  have hx0 : F X i=1 := by
    dsimp [X]
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _=δ/δ := by dsimp [δ];ring
      _=1 := div_self hδ
  have hx1 : F X j=0 := by
    dsimp [X]
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hy0 : F Y i=0 := by
    dsimp [Y]
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hy1 : F Y j=1 := by
    dsimp [Y]
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _=δ/δ := by dsimp [δ];ring
      _=1 := div_self hδ
  let c:=G X i
  have hGX (v : Fin k) : G X v=c*F X v := by
    have he:=hd X i v
    rw [hx0,one_mul] at he
    dsimp [c]
    linear_combination he
  have hGY0 : G Y i=0 := by
    have he:=hd Y j i
    simpa [hy0,hy1] using he
  have hXY:=hd (X+Y) i j
  simp only [map_add,Pi.add_apply,hx0,hx1,hy0,hy1,hGY0,
    (hGX j),mul_zero,add_zero,zero_add,one_mul] at hXY
  have hGY1 : G Y j=c := by
    dsimp [c]
    exact sub_eq_zero.mp hXY
  have hcomp (z : V) : G z i=c*F z i ∧ G z j=c*F z j := by
    have h1:=hd (X+z) i j
    have h2:=hd (Y+z) i j
    have h0:=hd z i j
    simp only [map_add,Pi.add_apply,hx0,hx1,hy0,hy1,hGX j,
      hGY0,hGY1,mul_zero,zero_add] at h1 h2
    change (1+F z i)*(G z j) - F z j*(c+G z i)=0 at h1
    constructor
    · linear_combination h0-h2
    · linear_combination h1-h0
  refine ⟨c,?_⟩
  ext z v
  change G z v=c*F z v
  have h1:=hd (X+z) i v
  have h0:=hd z i v
  simp only [map_add,Pi.add_apply,hx0,hGX v,(hcomp z).1] at h1
  change (1+F z i)*(c*F X v+G z v) -
    (F X v+F z v)*(c+c*F z i)=0 at h1
  rw [(hcomp z).1] at h0
  linear_combination h1-h0

/-- The rank-one alternative of the same argument.  A nonzero map
whose every pair of values has zero minor fixes the same line for
every pointwise-dependent map, including on the kernel of the first. -/
theorem pointwise_common_line1405 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k : ℕ} (F G : V →ₗ[ℂ] (Fin k→ℂ))
    (hR : ∀ x y i j,F x i*F y j-F x j*F y i=0)
    (hd : ∀ x i j,F x i*G x j-F x j*G x i=0)
    (x : V) (i : Fin k) (hi : F x i≠0) :
    ∀ y, ∃ c : ℂ,G y=c • F x := by
  intro y
  refine ⟨G y i/F x i,?_⟩
  funext j
  change G y j=(G y i/F x i)*F x j
  have h0:=hR x y i j
  have hg:=hd y i j
  by_cases hy : F y i=0
  · have hyj : F y j=0 := by
      rw [hy,mul_zero,sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hi
    have hxy:=hd (x+y) i j
    simp only [map_add,Pi.add_apply,hy,hyj,add_zero] at hxy
    have hh:=hd x i j
    have h : F x i*G y j=F x j*G y i := by linear_combination hxy-hh
    field_simp
    linear_combination h
  · have h : F x i*G y j=F x j*G y i := by
      apply mul_left_cancel₀ hy
      linear_combination F x i*hg+G y i*h0
    field_simp
    linear_combination h

#print axioms pointwise_rank_two_proportional1405
#print axioms pointwise_common_line1405
end RectangularH3.EvenDivisor
