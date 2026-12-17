import ProjectiveRecordFrameWitness142

/-! Transport the actual radial quotient through the physical normalization.
The new frame has, in its radial slots, exactly the transformed original
radial columns, so its readout kills precisely the true radial span. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K U I W : Type*} [Field K] [Fintype U] [Fintype I] [Fintype W]
  [DecidableEq U] [DecidableEq I] [DecidableEq W]

def transportedQuotient142 (e : I ⊕ W ≃ U) (F N : Matrix U U K) : Matrix W U K :=
  quotientRows142 e * F⁻¹ * N

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem quotientRows_mulVec142 (e : I ⊕ W ≃ U) (u : U → K) (w : W) :
    (quotientRows142 (K:=K) e *ᵥ u) w = u (e (.inr w)) := by
  classical
  simp [quotientRows142,Matrix.mulVec,dotProduct,ite_mul]

omit [DecidableEq I] [DecidableEq W] in
theorem transported_quotient_exact142 (e : I ⊕ W ≃ U)
    (R : Matrix U I K) (F N : Matrix U U K) (hF : IsUnit F.det) (hN : IsUnit N.det)
    (hCols : F.submatrix _root_.id (fun i => e (.inl i)) = N*R) :
    LinearMap.ker (transportedQuotient142 e F N).mulVecLin = LinearMap.range R.mulVecLin := by
  classical
  let Q := transportedQuotient142 e F N
  have hQ (u : U → K) :
      Q *ᵥ u = quotientRows142 e *ᵥ (F⁻¹ *ᵥ (N *ᵥ u)) := by
    simp [Q,transportedQuotient142,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hLeft (r : I → K) :
      F *ᵥ ((Sum.elim r (0:W→K)) ∘ e.symm) = N *ᵥ (R *ᵥ r) := by
    rw [Matrix.mulVec_mulVec,← hCols]
    calc
      F *ᵥ ((Sum.elim r (0:W→K)) ∘ e.symm) =
       (F.submatrix _root_.id e) *ᵥ Sum.elim r (0:W→K) := by
          rw [Matrix.submatrix_mulVec_equiv]
          rfl
      _ = _ := by
        rw [show F.submatrix _root_.id e =
            Matrix.fromCols (F.submatrix _root_.id (fun i => e (.inl i)))
              (F.submatrix _root_.id (fun w => e (.inr w))) from by ext p (i|w) <;> rfl,
          Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,add_zero]
  ext u
  constructor
  · intro hu
    have hZero : Q*ᵥu=0 := LinearMap.mem_ker.mp hu
    rw [hQ] at hZero
    let v := F⁻¹ *ᵥ (N *ᵥ u)
    have hv (w : W) : v (e (.inr w))=0 := by
      have hh := congrFun hZero w
      rwa [quotientRows_mulVec142] at hh
    let r : I → K := fun i => v (e (.inl i))
    have hV : v=(Sum.elim r (0:W→K)) ∘ e.symm := by
      funext p
      obtain ⟨p,rfl⟩ := e.surjective p
      cases p with
      | inl i => simp [r]
      | inr w => simpa [Function.comp_def] using hv w
    have hEq : N*ᵥu=N*ᵥ(R*ᵥr) := by
      rw [← hLeft,← hV]
      change N*ᵥu=F*ᵥ(F⁻¹*ᵥ(N*ᵥu))
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hF,Matrix.one_mulVec]
    have hu' := congrArg (N⁻¹ *ᵥ ·) hEq
    simp only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hN,Matrix.one_mul,Matrix.one_mulVec] at hu'
    exact ⟨r,hu'.symm⟩
  · rintro ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Q*ᵥ(R*ᵥr)=0
    rw [hQ,← hLeft]
    have hInv (x : U → K) : F⁻¹*ᵥ(F*ᵥx)=x := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hF,Matrix.one_mulVec]
    rw [hInv]
    funext w
    rw [quotientRows_mulVec142]
    simp

omit [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W] in
theorem transported_quotient_surjective142 (e : I ⊕ W ≃ U)
    (F N : Matrix U U K) (hF : IsUnit F.det) (hN : IsUnit N.det) :
    Function.Surjective (transportedQuotient142 e F N).mulVec := by
  intro y
  let v : U → K := (Sum.elim (0:I→K) y) ∘ e.symm
  refine ⟨N⁻¹*ᵥ(F*ᵥv),?_⟩
  have hP : quotientRows142 e*ᵥv=y := by
    funext j
    rw [quotientRows_mulVec142]
    simp [v,Function.comp_def]
  have hNVec (x : U → K) : N*ᵥ(N⁻¹*ᵥx)=x := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hN,Matrix.one_mulVec]
  have hFVec (x : U → K) : F⁻¹*ᵥ(F*ᵥx)=x := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hF,Matrix.one_mulVec]
  calc
    transportedQuotient142 e F N *ᵥ (N⁻¹*ᵥ(F*ᵥv)) =
        quotientRows142 e *ᵥ (F⁻¹*ᵥ(N*ᵥ(N⁻¹*ᵥ(F*ᵥv)))) := by
      simp only [transportedQuotient142,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = y := by rw [hNVec,hFVec,hP]

#print axioms transported_quotient_exact142
#print axioms transported_quotient_surjective142
end
end RectangularH3.Projective
