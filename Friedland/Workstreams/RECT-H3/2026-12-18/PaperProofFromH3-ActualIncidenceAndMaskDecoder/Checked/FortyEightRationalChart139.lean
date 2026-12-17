import FortyEightRealChart136
import FortyEightRowMinor
import ContactOpen

namespace RectangularH3.FortyEight
open MvPolynomial Matrix Module Set
noncomputable section
variable {σ : Type*}

theorem generic_of_real_cleared_chart139 {G E : Type*} [Fintype G]
    (g : G → MvPolynomial σ ℝ) (p : E → MvPolynomial σ ℝ)
    (U : Set (σ → ℝ)) (hU : IsOpen U) (hn : U.Nonempty)
    (hg : ∀ i, g i ≠ 0) (hp : ∀ i z, z ∈ U → eval z (p i) = 0)
    (P : (σ → ℂ) → Prop)
    (chart : ∀ z,
      (∀ i, eval z ((g i).map Complex.ofRealHom) ≠ 0) →
      (∀ i, eval z ((p i).map Complex.ofRealHom) = 0) → P z) :
    Contact.Generic P := by
  classical
  let d := fun i => (g i).map Complex.ofRealHom
  have hd (i : G) : d i ≠ 0 := by
    intro h
    apply hg i
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa only [map_zero] using h
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), ?_⟩
  intro z hz
  rw [map_prod] at hz
  exact chart z (fun i => Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ _))
    (fun i => rational_chart_identities_complex136 p U hU hn hp i z)

def realPolyMatrix139 {I J : Type*} (M : Matrix I J (MvPolynomial σ ℝ))
    (z : σ → ℝ) : Matrix I J ℝ := M.map (eval z)

def complexPolyMatrix139 {I J : Type*} (M : Matrix I J (MvPolynomial σ ℝ))
    (z : σ → ℂ) : Matrix I J ℂ := M.map ((eval z).comp (MvPolynomial.map Complex.ofRealHom))

theorem realPoly_minor139 {I J : Type*} {k : ℕ}
    (M : Matrix I J (MvPolynomial σ ℝ)) (t : Fin k → I) (s : Fin k → J)
    (z : σ → ℝ) :
    ((realPolyMatrix139 M z).submatrix t s).det = eval z ((M.submatrix t s).det) := by
  change (((eval z).mapMatrix (M.submatrix t s))).det = _
  rw [RingHom.map_det]

theorem complexPoly_minor139 {I J : Type*} {k : ℕ}
    (M : Matrix I J (MvPolynomial σ ℝ)) (t : Fin k → I) (s : Fin k → J)
    (z : σ → ℂ) :
    ((complexPolyMatrix139 M z).submatrix t s).det =
      eval z (((M.submatrix t s).det).map Complex.ofRealHom) := by
  change ((((eval z).comp (MvPolynomial.map Complex.ofRealHom)).mapMatrix
    (M.submatrix t s))).det = _
  exact (RingHom.map_det ((eval z).comp (MvPolynomial.map Complex.ofRealHom)) _).symm

theorem complexPoly_rank_le_of_real_open139 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ ℝ)) (k : ℕ)
    (U : Set (σ → ℝ)) (hU : IsOpen U) (hn : U.Nonempty)
    (h : ∀ z ∈ U, finrank ℝ (Submodule.span ℝ (range (realPolyMatrix139 M z).col)) ≤ k)
    (w : σ → ℂ) :
    finrank ℂ (Submodule.span ℂ (range (complexPolyMatrix139 M w).col)) ≤ k := by
  by_contra! hb
  obtain ⟨t,s,hdet⟩ := (minor_rank_iff (complexPolyMatrix139 M w) (d := k+1)).mp hb
  apply hdet
  rw [complexPoly_minor139]
  refine rational_chart_identities_complex136 (fun _ : Unit => (M.submatrix t s).det)
    U hU hn (fun _ z hz => ?_) () w
  rw [← realPoly_minor139]
  by_contra hnz
  have hbad := (minor_rank_iff (realPolyMatrix139 M z) (d := k+1)).mpr ⟨t,s,hnz⟩
  exact (Nat.not_succ_le_self k) (hbad.trans (h z hz))

private theorem smul_matrix_minor_zero139 {F I J : Type*} [Field F] {k : ℕ}
    (A : Matrix I J F) (d : F) (hd : d ≠ 0) (t : Fin k → I) (s : Fin k → J) :
    ((d • A).submatrix t s).det = 0 ↔ (A.submatrix t s).det = 0 := by
  change ((d • (A.submatrix t s)).det = 0) ↔ _
  rw [Matrix.det_smul, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hd)

private theorem smul_column_rank_le139 {F I J : Type*} [Field F] [Fintype I] [Fintype J]
    (A : Matrix I J F) (d : F) (hd : d ≠ 0) (k : ℕ) :
    finrank F (Submodule.span F (range (d • A).col)) ≤ k ↔
      finrank F (Submodule.span F (range A.col)) ≤ k := by
  constructor <;> intro h <;> by_contra! hh
  · obtain ⟨t,s,hm⟩ := (minor_rank_iff A (d := k+1)).mp hh
    have hbad := (minor_rank_iff (d • A) (d := k+1)).mpr
      ⟨t,s,fun hn => hm ((smul_matrix_minor_zero139 A d hd t s).mp hn)⟩
    exact (Nat.not_succ_le_self k) (hbad.trans h)
  · obtain ⟨t,s,hm⟩ := (minor_rank_iff (d • A) (d := k+1)).mp hh
    have hbad := (minor_rank_iff A (d := k+1)).mpr
      ⟨t,s,fun hn => hm ((smul_matrix_minor_zero139 A d hd t s).mpr hn)⟩
    exact (Nat.not_succ_le_self k) (hbad.trans h)

theorem complexRational_rank_le_of_real_open139 {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ ℝ)) (d : MvPolynomial σ ℝ) (k : ℕ)
    (U : Set (σ → ℝ)) (hU : IsOpen U) (hn : U.Nonempty)
    (hd : ∀ z ∈ U, eval z d ≠ 0)
    (h : ∀ z ∈ U, finrank ℝ (Submodule.span ℝ
      (range (((eval z d)⁻¹ : ℝ) • realPolyMatrix139 M z).col)) ≤ k) :
    Contact.Generic (fun z : σ → ℂ =>
      let d' := eval z (d.map Complex.ofRealHom)
      d' ≠ 0 ∧ finrank ℂ (Submodule.span ℂ
        (range ((d'⁻¹ : ℂ) • complexPolyMatrix139 M z).col)) ≤ k) := by
  have hd0 : d ≠ 0 := by
    obtain ⟨z,hz⟩ := hn
    intro he
    apply hd z hz
    simp [he]
  have hd1 : d.map Complex.ofRealHom ≠ 0 := by
    intro hzero
    apply hd0
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa only [map_zero] using hzero
  refine ⟨d.map Complex.ofRealHom,hd1,fun z hz => ⟨hz,?_⟩⟩
  apply (smul_column_rank_le139 _ _ (inv_ne_zero hz) k).mpr
  apply complexPoly_rank_le_of_real_open139 M k U hU hn _ z
  intro w hw
  exact (smul_column_rank_le139 _ _ (inv_ne_zero (hd w hw)) k).mp (h w hw)

#print axioms complexRational_rank_le_of_real_open139
#print axioms generic_of_real_cleared_chart139
#print axioms complexPoly_rank_le_of_real_open139
end
end RectangularH3.FortyEight
