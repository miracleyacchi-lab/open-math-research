import FourierWordCycle129

namespace RectangularH3.Fourier129

open scoped BigOperators

/-- Exact scalar coefficient after the two Fourier basis changes.
The second case is meaningful only at marked k positions and u≠0. -/
noncomputable def scalarStep129 {K : Type*} [Field K]
    (e s k : ℕ) (u : K) (w : ℕ → K) (j : ℕ) : K :=
  if floorWord e s (k+j) = 0 then u else u*w j/(w j-1)

/-- Homogeneous Fourier coefficient system on one common cyclic orbit.
The return condition is used only on a cycle with no source or sink. -/
theorem Fourier_scalar_orbit_zero129 {K : Type*} [Field K] {e b s d : ℕ}
    (he : 0<e) (hb : 0<b) (hs : s≤e) (hd : d≤b)
    (hbudget : s*b+d*e≤e*b) (k i : ℕ)
    (u : K) (hu : u≠0) (w h z v : ℕ → K)
    (hW : ∀ j, floorWord e s (k+j) ≠ 0 → w j ≠ 0 ∧ w j ≠ 1)
    (hhper : ∀ j, h (j+e*b)=h j)
    (hzper : ∀ j, z (j+e*b)=z j) (hvper : ∀ j, v (j+e*b)=v j)
    (hrec : ∀ j, h (j+1)=u*h j+z (j+1))
    (hout : ∀ j, v (j+1)=h (j+1)-w (j+1)*z (j+1))
    (hZ : ∀ j, floorWord e s (k+j)=0 → z j=0)
    (hV : ∀ j, floorWord b d (i+j)=0 → v j=0)
    (hreturn : (∀ j, ¬sourceWord e b s d k i j) → (∀ j, ¬sinkWord e b s d k i j) →
      (∏ r ∈ Finset.range (e*b), scalarStep129 e s k u w (r+1)) ≠ 1) :
    (∀ j, h j=0) ∧ (∀ j, z j=0) ∧ (∀ j, v j=0) := by
  have hh : ∀ j, h j=0 := by
    apply coded_word_cycle_zero he hb hs hd hbudget k i h (scalarStep129 e s k u w)
      hhper ?_ ?_ hreturn
    · intro j hT
      obtain ⟨ha,hb'⟩ := hT
      have hz0 := hZ (j+1) ha
      have hv0 := hV (j+1) hb'
      have hnext : h (j+1)=0 := by simpa [hz0,hv0] using (hout j).symm
      have hprev : u*h j=0 := by simpa [hz0,hnext] using (hrec j).symm
      exact ⟨(mul_eq_zero.mp hprev).resolve_left hu,hnext⟩
    · intro j hns _
      by_cases hI : floorWord e s (k+(j+1))=0
      · refine ⟨by simpa only [scalarStep129,if_pos hI] using hu,?_⟩
        simpa only [scalarStep129,if_pos hI,hZ (j+1) hI,add_zero] using hrec j
      have hD : floorWord b d (i+(j+1))=0 := by
        by_contra hd'
        exact hns ⟨hI,hd'⟩
      obtain ⟨hw,hw1⟩ := hW (j+1) hI
      have hden : w (j+1)-1 ≠ 0 := sub_ne_zero.mpr hw1
      have hzexpr : z (j+1)=h (j+1)-u*h j := eq_sub_of_add_eq' (hrec j).symm
      have hv : h (j+1)=w (j+1)*z (j+1) := by
        apply sub_eq_zero.mp
        exact (hout j).symm.trans (hV (j+1) hD)
      have hlin : h (j+1)*(w (j+1)-1) = (u*w (j+1))*h j := by
        calc
          _ = w (j+1)*h (j+1)-h (j+1) := by ring
          _ = w (j+1)*h (j+1)-w (j+1)*z (j+1) :=
            congrArg (fun X => w (j+1)*h (j+1)-X) hv
          _ = _ := by rw [hzexpr]; ring
      refine ⟨?_,?_⟩
      · simpa only [scalarStep129,if_neg hI] using div_ne_zero (mul_ne_zero hu hw) hden
      · rw [scalarStep129,if_neg hI,div_mul_eq_mul_div]
        exact (eq_div_iff hden).2 hlin
  have hzp : ∀ j, z (j+1)=0 := by
    intro j
    simpa only [hh (j+1),hh j,mul_zero,zero_add] using (hrec j).symm
  have hvp : ∀ j, v (j+1)=0 := by
    intro j
    simp only [hout j,hh (j+1),hzp j,mul_zero,sub_zero]
  have hp : 0<e*b := Nat.mul_pos he hb
  have hpos (j : ℕ) : j+e*b-1+1=j+e*b := by omega
  constructor
  · exact hh
  constructor
  · intro j
    rw [← hzper j,← hpos j]
    exact hzp _
  · intro j
    rw [← hvper j,← hpos j]
    exact hvp _

/-- Multipliers of the form constant times a positive power of u give
exactly the monomial return product used to select u over an infinite
field. No implication from dimension counting is involved. -/
theorem monomial_return129 {K : Type*} [CommMonoid K] (u : K)
    (C : ℕ → K) (m : ℕ → ℕ) (p : ℕ) :
    (∏ j ∈ Finset.range p, C j * u^(m j)) =
      (∏ j ∈ Finset.range p, C j) * u^(∑ j ∈ Finset.range p, m j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ,ih,Finset.prod_range_succ,Finset.sum_range_succ,pow_add]
    ac_rfl

#print axioms Fourier_scalar_orbit_zero129
#print axioms monomial_return129
end RectangularH3.Fourier129
