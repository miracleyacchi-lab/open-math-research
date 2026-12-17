import ProjectivePairChartFromRank140

/-! Polynomial representatives of genuine conormals through both endpoints
of one parameter line, with possibly different adjugate pivots. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J]

theorem genuine_conormal_through_zero141 (F : Matrix I J K[X])
    (f : Matrix J Unit K)
    (hmax : ∀ t : K, (atParam F t).rank ≤ (atParam F 0).rank)
    (hf : (atParam F 0)*f=0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 0=1 ∧ atParam N 0=f ∧
      ∀ t : K, d.eval t ≠ 0 → atParam F t * atParam N t=0 := by
  classical
  have hArc := polynomial_first_coeff_maps_relations132 F 1 (by simp) (fun t _ => hmax t)
  have hfc : f.col () ∈ LinearMap.ker (atParam F 0).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    change ((atParam F 0)*f).col ()=0
    rw [hf]
    rfl
  obtain ⟨v,hv⟩ := hArc hfc
  let g : Matrix J Unit K := Matrix.of fun j _ => -v j
  have hg : pCoeff 1 F*f + (atParam F 0)*g=0 := by
    ext i j
    cases j
    have hh := congrFun hv i
    change ((atParam F 0) *ᵥ v) i = (pCoeff 1 F *ᵥ f.col ()) i at hh
    have hh' : (pCoeff 1 F*f) i () = ((atParam F 0) *ᵥ v) i := hh.symm
    change (pCoeff 1 F*f) i () + ((atParam F 0)*g) i ()=0
    rw [hh']
    change ((atParam F 0) *ᵥ v) i + ((atParam F 0) *ᵥ (-v)) i=0
    rw [Matrix.mulVec_neg,Pi.neg_apply,add_neg_cancel]
  obtain ⟨N,d,hd,hN,_,hOpen⟩ := genuine_kernel_arc_of_polynomial140 F f g hmax hf hg
  exact ⟨N,d,hd,(coeff_zero_matrix132 N).symm.trans hN,hOpen⟩

def reversePolynomialMatrix141 {U V : Type*} (F : Matrix U V K[X]) : Matrix U V K[X] :=
  F.map (fun p => p.comp (1-Polynomial.X))

omit [Infinite K] in
theorem reversePolynomialMatrix_at141 {U V : Type*} (F : Matrix U V K[X]) (t : K) :
    atParam (reversePolynomialMatrix141 F) t = atParam F (1-t) := by
  ext i j
  simp [reversePolynomialMatrix141,atParam,Polynomial.eval_comp]

omit [Infinite K] in
private theorem reverseParameter_twice141 (t : K) : 1-(1-t)=t := by ring

theorem genuine_conormal_through_one141 (F : Matrix I J K[X])
    (f : Matrix J Unit K)
    (hmax : ∀ t : K, (atParam F t).rank ≤ (atParam F 1).rank)
    (hf : (atParam F 1)*f=0) :
    ∃ (N : Matrix J Unit K[X]) (d : K[X]), d.eval 1=1 ∧ atParam N 1=f ∧
      ∀ t : K, d.eval t ≠ 0 → atParam F t * atParam N t=0 := by
  classical
  let R := reversePolynomialMatrix141 F
  have hR0 : atParam R 0=atParam F 1 := by simp [R,reversePolynomialMatrix_at141]
  obtain ⟨N,d,hd,hN,hGood⟩ := genuine_conormal_through_zero141 R f
    (fun t => by rw [hR0,show atParam R t=atParam F (1-t) from reversePolynomialMatrix_at141 ..];
                 exact hmax _)
    (by rwa [hR0])
  refine ⟨reversePolynomialMatrix141 N,d.comp (1-Polynomial.X),?_,?_,?_⟩
  · simpa [Polynomial.eval_comp] using hd
  · simpa [reversePolynomialMatrix_at141] using hN
  · intro t ht
    have h := hGood (1-t) (by simpa only [Polynomial.eval_comp,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_X] using ht)
    change atParam (reversePolynomialMatrix141 F) (1-t)*atParam N (1-t)=0 at h
    rw [reversePolynomialMatrix_at141,reverseParameter_twice141] at h
    simpa only [reversePolynomialMatrix_at141] using h

#print axioms genuine_conormal_through_zero141
#print axioms genuine_conormal_through_one141
end
end RectangularH3.Projective
