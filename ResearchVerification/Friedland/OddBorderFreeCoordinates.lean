import ResearchVerification.Friedland.EvenBorderConormal

/-! Odd-border free-coordinate elimination. Adjacent pairs use two
distinct linear evaluations at each coordinate pair. The coupled
coordinate on four slices uses the exact four-moment equations
at positive distinct slopes, with no numerical determinant assumption. -/

namespace ResearchVerification.Friedland.OddBorderFreeCoordinates

open scoped BigOperators
open EvenBorderConormal

theorem two_evaluations_zero (u v x y : ℂ) (hne : u≠v)
    (h₀ : x+u*y=0) (h₁ : x+v*y=0) : x=0 ∧ y=0 := by
  have h : (u-v)*y=0 := by linear_combination h₀-h₁
  have hy := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hy] using h₀,hy⟩

/-- For each cyclic edge, both endpoint evaluations are separated by
their distinct head slopes. Each vertex receives its own and its
predecessor's evaluation, so the entire two-coordinate family vanishes. -/
theorem cycle_pair_zero {I : Type*} (next : I ≃ I)
    (hne : ∀ i, next i≠i) (t theta : I → ℂ)
    (ht : Function.Injective t) (hθ : Function.Injective theta)
    (x y : I → ℂ)
    (h₀ : ∀ i, (x i+theta i*y i)+(x (next i)+theta i*y (next i))=0)
    (h₁ : ∀ i, t i*(x i+theta i*y i)+
      t (next i)*(x (next i)+theta i*y (next i))=0) :
    x=0 ∧ y=0 := by
  have each (i : I) :
      x i+theta i*y i=0 ∧ x (next i)+theta i*y (next i)=0 :=
    paired_zero _ _ _ _ (fun h => hne i (ht h.symm)) (h₀ i) (h₁ i)
  have hall (i : I) : x i=0 ∧ y i=0 := by
    have H := (each (next.symm i)).2
    rw [next.apply_symm_apply] at H
    have hd : theta i≠theta (next.symm i) := by
      intro he
      have h := congrArg next (hθ he)
      rw [next.apply_symm_apply] at h
      exact hne i h
    exact two_evaluations_zero _ _ _ _ hd (each i).1 H
  exact ⟨funext fun i => (hall i).1,funext fun i => (hall i).2⟩

/-- A polynomial of degree four with missing linear coefficient
isolates one node from three other positive nodes. Its explicit
expression avoids any determinant or genericity assertion. -/
theorem isolate_moment (t u v w : ℝ) (ht : 0<t) (hu : 0<u)
    (hv : 0<v) (hw : 0<w) (htu : t≠u) (htv : t≠v) (htw : t≠w)
    (x y z q : ℂ)
    (h0 : x+y+z+q=0)
    (h2 : (t:ℂ)^2*x+(u:ℂ)^2*y+(v:ℂ)^2*z+(w:ℂ)^2*q=0)
    (h3 : (t:ℂ)^3*x+(u:ℂ)^3*y+(v:ℂ)^3*z+(w:ℂ)^3*q=0)
    (h4 : (t:ℂ)^4*x+(u:ℂ)^4*y+(v:ℂ)^4*z+(w:ℂ)^4*q=0) : x=0 := by
  let A : ℂ := (u:ℂ)+(v:ℂ)+(w:ℂ)
  let B : ℂ := (u:ℂ)*(v:ℂ)+(u:ℂ)*(w:ℂ)+(v:ℂ)*(w:ℂ)
  let D : ℂ := (u:ℂ)*(v:ℂ)*(w:ℂ)
  let P (s : ℂ) := (s-(u:ℂ))*(s-(v:ℂ))*(s-(w:ℂ))*(B*s+D)
  have hpoly (s : ℂ) : P s=B*s^4+(D-B*A)*s^3+(B^2-D*A)*s^2-D^2 := by
    dsimp [P,A,B,D]
    ring
  have hpU : P u=0 := by simp [P]
  have hpV : P v=0 := by simp [P]
  have hpW : P w=0 := by simp [P]
  have hsum : x*P t+y*P u+z*P v+q*P w=0 := by
    rw [hpoly,hpoly,hpoly,hpoly]
    linear_combination B*h4+(D-B*A)*h3+(B^2-D*A)*h2-D^2*h0
  rw [hpU,hpV,hpW,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hsum
  have htu' : (t:ℂ)-(u:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htu
  have htv' : (t:ℂ)-(v:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htv
  have htw' : (t:ℂ)-(w:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast htw
  have hpos : 0<(u*v+u*w+v*w)*t+u*v*w := by positivity
  have hlast : B*(t:ℂ)+D≠0 := by
    dsimp [B,D]
    exact_mod_cast (ne_of_gt hpos)
  have hp : P t≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero htu' htv') htw') hlast
  exact (mul_eq_zero.mp hsum).resolve_right hp

/-- The four moment equations at positive distinct nodes have
zero kernel, for complex coefficients. -/
theorem four_moments_zero (t : Fin 4 → ℝ) (f : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (h0 : ∑ i, f i=0)
    (h2 : ∑ i, ((t i:ℂ)^2)*f i=0)
    (h3 : ∑ i, ((t i:ℂ)^3)*f i=0)
    (h4 : ∑ i, ((t i:ℂ)^4)*f i=0) : f=0 := by
  have hn (i j : Fin 4) (h : i≠j) : t i≠t j := fun he => h (hinj he)
  simp only [Fin.sum_univ_four] at h0 h2 h3 h4
  funext i
  fin_cases i
  · exact isolate_moment _ _ _ _ (hpos 0) (hpos 1) (hpos 2) (hpos 3)
      (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 0 3 (by decide))
      _ _ _ _ h0 h2 h3 h4
  · apply isolate_moment (t 1) (t 0) (t 2) (t 3)
      (hpos 1) (hpos 0) (hpos 2) (hpos 3)
      (hn 1 0 (by decide)) (hn 1 2 (by decide)) (hn 1 3 (by decide))
      (f 1) (f 0) (f 2) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 2) (t 0) (t 1) (t 3)
      (hpos 2) (hpos 0) (hpos 1) (hpos 3)
      (hn 2 0 (by decide)) (hn 2 1 (by decide)) (hn 2 3 (by decide))
      (f 2) (f 0) (f 1) (f 3)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  · apply isolate_moment (t 3) (t 0) (t 1) (t 2)
      (hpos 3) (hpos 0) (hpos 1) (hpos 2)
      (hn 3 0 (by decide)) (hn 3 1 (by decide)) (hn 3 2 (by decide))
      (f 3) (f 0) (f 1) (f 2)
    · linear_combination h0
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4

/-- The actual coupled coordinate has p_i=t_i^3 q_i. One old
point on four slices therefore provides exactly the four moments. -/
theorem four_coupled_zero (t : Fin 4 → ℝ) (p q : Fin 4 → ℂ)
    (hpos : ∀ i, 0<t i) (hinj : Function.Injective t)
    (hrel : ∀ i, p i=(t i:ℂ)^3*q i)
    (hp0 : ∑ i, p i=0) (hp1 : ∑ i, (t i:ℂ)*p i=0)
    (hq0 : ∑ i, q i=0) (hq2 : ∑ i, (t i:ℂ)^2*q i=0) :
    p=0 ∧ q=0 := by
  have h3 : ∑ i, (t i:ℂ)^3*q i=0 := by simpa only [← hrel] using hp0
  have h4 : ∑ i, (t i:ℂ)^4*q i=0 := by
    rw [show (∑ i, (t i:ℂ)^4*q i)=∑ i, (t i:ℂ)*p i from by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrel]
      ring]
    exact hp1
  have hq := four_moments_zero t q hpos hinj hq0 hq2 h3 h4
  exact ⟨funext fun i => by rw [hrel,hq]; simp,hq⟩

#print axioms cycle_pair_zero
#print axioms four_coupled_zero

end ResearchVerification.Friedland.OddBorderFreeCoordinates
