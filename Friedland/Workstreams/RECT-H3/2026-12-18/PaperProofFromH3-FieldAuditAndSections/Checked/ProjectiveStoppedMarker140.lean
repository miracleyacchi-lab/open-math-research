import ProjectivePolynomialConormal140

/-! Stopped-mark support derivative: one fixed literal two-arm test
against the same genuine moving conormal, with no chosen extension
of the particular marked form. -/
namespace RectangularH3.Projective
open Matrix LinearMap Polynomial
noncomputable section

variable {K I U V C : Type*} [Field K] [Infinite K] [Fintype I] [Fintype U]
  [Fintype V] [Fintype C]

omit [Infinite K] [Fintype U] [Fintype C] in
private theorem coeff1_of_const_mul140 (L : Matrix U V K) (T : Matrix V C K[X]) :
    pCoeff 1 (L.map Polynomial.C*T) = L*pCoeff 1 T := by
  have h0 : pCoeff 0 (L.map Polynomial.C) = L := by
    ext i j
    simp [pCoeff]
  have h1 : pCoeff 1 (L.map Polynomial.C) = 0 := by
    ext i j
    simp [pCoeff]
  rw [pCoeff_mul_one,h0,h1,Matrix.zero_mul,zero_add]

theorem stopped_marker_derivative_into_range140
    (L : Matrix U V K) (N : Matrix (V × C) Unit K[X])
    (f g : Matrix (V × C) Unit K) (d q : K[X])
    (hq : q.eval 0 ≠ 0)
    (h0 : pCoeff 0 N=f) (h1 : pCoeff 1 N=d.coeff 1 • f+g)
    (hMax : ∀ t : K, q.eval t ≠ 0 →
      (L*conormalMatrix139 (atParam N t)).rank ≤ (L*conormalMatrix139 f).rank)
    (e : C → K) (he : (L*conormalMatrix139 f) *ᵥ e=0) :
    (L*conormalMatrix139 g) *ᵥ e ∈ LinearMap.range (L*conormalMatrix139 f).mulVecLin := by
  classical
  let X := L.map Polynomial.C * conormalMatrix139 N
  have hat (t : K) : atParam X t = L*conormalMatrix139 (atParam N t) := by
    rw [show X = L.map Polynomial.C * conormalMatrix139 N from rfl]
    rw [atParam_mul,atParam_const]
    rfl
  have h0' : atParam X 0 = L*conormalMatrix139 f := by
    rw [hat,← coeff_zero_matrix132,h0]
  have h1' : pCoeff 1 X = d.coeff 1 • (L*conormalMatrix139 f) + L*conormalMatrix139 g := by
    rw [show X = L.map Polynomial.C * conormalMatrix139 N from rfl, coeff1_of_const_mul140]
    change L*conormalMatrix139 (pCoeff 1 N) = _
    rw [h1]
    change L*(d.coeff 1 • conormalMatrix139 f+conormalMatrix139 g) = _
    rw [Matrix.mul_add,Matrix.mul_smul]
  have hh := polynomial_first_coeff_maps_relations132 X q hq
    (fun t ht => by rw [hat,h0']; exact hMax t ht)
  rw [h0',h1'] at hh
  have he' : e ∈ LinearMap.ker (L*conormalMatrix139 f).mulVecLin :=
    LinearMap.mem_ker.mpr he
  have H := hh he'
  change ((d.coeff 1 • (L*conormalMatrix139 f) + L*conormalMatrix139 g) *ᵥ e) ∈
    LinearMap.range (L*conormalMatrix139 f).mulVecLin at H
  rwa [Matrix.add_mulVec, Matrix.smul_mulVec,he,smul_zero,zero_add] at H

/-- The input is an actual polynomial Jacobian with a stationary test
matrix L at the chosen mark, an admissible first-order conormal, and
maximal ranks on the genuine Jacobian rank locus. -/
theorem stopped_marker_on_genuine_arc140
    (F : Matrix I (V × C) K[X]) (L : Matrix U V K)
    (f g : Matrix (V × C) Unit K)
    (hMax : ∀ t : K, (atParam F t).rank ≤ (atParam F 0).rank)
    (hf : atParam F 0 * f = 0)
    (hg : pCoeff 1 F*f+atParam F 0*g=0)
    (hMark : ∀ (t : K) (n : Matrix (V × C) Unit K),
      (atParam F t).rank = (atParam F 0).rank → atParam F t*n=0 →
      (L*conormalMatrix139 n).rank ≤ (L*conormalMatrix139 f).rank)
    (e : C → K) (he : (L*conormalMatrix139 f) *ᵥ e=0) :
    (L*conormalMatrix139 g) *ᵥ e ∈ LinearMap.range (L*conormalMatrix139 f).mulVecLin := by
  classical
  obtain ⟨N,d,hd,h0,h1,hA⟩ := genuine_kernel_arc_of_polynomial140 F f g hMax hf hg
  obtain ⟨p,hp,hlow⟩ := polynomial_arc_rank_at_least F
  apply stopped_marker_derivative_into_range140 L N f g d (p*d) (by simp [hp,hd]) h0 h1 _ e he
  intro t ht
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  exact hMark t (atParam N t) ((hMax t).antisymm (hlow t ht.1)) (hA t ht.2)

#print axioms stopped_marker_derivative_into_range140
#print axioms stopped_marker_on_genuine_arc140
end
end RectangularH3.Projective
