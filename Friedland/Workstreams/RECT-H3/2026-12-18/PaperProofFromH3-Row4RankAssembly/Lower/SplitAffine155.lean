import SplitSeatRank153
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.SmallWide.SplitReverse153
open Matrix MvPolynomial
open scoped Matrix
noncomputable section

variable {F : Type*} [Field F] [Infinite F]
variable {M U I K T G : Type*}
variable [Fintype M] [Fintype U] [Fintype I] [Fintype K] [Fintype G]

omit [Infinite F] in
private theorem right_inverse {D E : Type*} [Fintype D] [Fintype E] [DecidableEq E]
    (N : Matrix E D F) (hn : Function.Surjective N.mulVec) :
    ∃ R : Matrix D E F, N*R=1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp hn

/-- Vary the owner's raw matrix only by columns in the already-fixed
successor, and retain both injectivity of the owner and onto projection
for the next reverse step.  All slot tests use this same raw matrix. -/
theorem reverse_affine_slot_step
    {J : G → Type*} [∀ g,Fintype (J g)]
    (A : Matrix T M F) (B : Matrix K M F) (H : Matrix M U F)
    (hAH : A*H=0) (hBH : Function.Surjective (B*H).mulVec)
    (Y₀ : Matrix M I F) (hY₀ : Function.Injective Y₀.mulVec)
    (onto : Matrix K I F) (honto : Function.Surjective onto.mulVec)
    (R : ∀ g,Matrix (J g) K F) (C₀ : ∀ g,Matrix I (J g) F)
    (hR : ∀ g,Function.Surjective (R g).mulVec)
    (hC : ∀ g,Function.Injective (C₀ g).mulVec) :
    ∃ Z : Matrix U I F, let Y := Y₀+H*Z
      A*Y=A*Y₀ ∧ Function.Injective Y.mulVec ∧
      Function.Surjective (B*Y).mulVec ∧
      ∀ g,Function.Injective (R g*(B*Y)*C₀ g).mulVec := by
  classical
  let ι : F →+* MvPolynomial (U×I) F := MvPolynomial.C
  let V : Matrix U I (MvPolynomial (U×I) F) := Matrix.of fun u i => X (u,i)
  let Y := Y₀.map ι + H.map ι * V
  have Yval (z : U×I→F) : Y.map (eval z) = Y₀+H*Matrix.of (fun u i => z (u,i)) := by
    dsimp [Y]
    rw [Matrix.map_add,Matrix.map_mul]
    · congr 1
      · ext i j
        simp [ι]
      · congr 1 <;> ext i j <;> simp [ι,V]
    · exact fun a b => map_add (eval z) a b
  obtain ⟨S,hS⟩ := right_inverse (B*H) hBH
  have hit (D : Matrix K I F) :
      ∃ Z : Matrix U I F, B*(Y₀+H*Z)=D := by
    refine ⟨S*(D-B*Y₀),?_⟩
    rw [Matrix.mul_add, ← Matrix.mul_assoc B, ← Matrix.mul_assoc, hS, Matrix.one_mul,
      add_sub_cancel]
  obtain ⟨L,hL⟩ := Y₀.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hY₀)
  let Lm := LinearMap.toMatrix' L
  have hLm : Lm*Y₀=1 := by
    apply Matrix.toLin'.injective
    change (Lm*Y₀).mulVecLin=(1 : Matrix I I F).mulVecLin
    apply LinearMap.ext
    intro x
    change (Lm*Y₀).mulVec x=(1 : Matrix I I F).mulVec x
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    rw [show Lm.mulVec (Y₀.mulVec x)=L (Y₀.mulVec x) by exact LinearMap.toMatrix'_mulVec _ _]
    exact DFunLike.congr_fun hL x
  let D₀ := (Lm.map ι * Y).det
  have hD₀ : D₀≠0 := by
    intro h
    have hz := congrArg (eval (fun _ : U×I => (0:F))) h
    rw [map_zero] at hz
    change eval _ ((Lm.map ι*Y).det)=0 at hz
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Yval] at hz
    have hll : (Lm.map ι).map (eval (fun _ : U×I => (0:F)))=Lm := by
      ext i j
      simp [ι]
    have hzz : (Matrix.of (fun (_ : U) (_ : I) => (0:F)))=0 := rfl
    rw [hll,hzz,Matrix.mul_zero,add_zero,hLm,Matrix.det_one] at hz
    exact one_ne_zero hz
  obtain ⟨T₀,hT₀⟩ := right_inverse onto honto
  let D₁ := (B.map ι*Y*T₀.map ι).det
  have BDval (z : U×I→F) :
      (B.map ι * Y).map (eval z)=B*(Y₀+H*Matrix.of (fun u i => z (u,i))) := by
    rw [Matrix.map_mul,Yval]
    congr 1
    ext i j
    simp [ι]
  have hD₁ : D₁≠0 := by
    obtain ⟨Z,hZ⟩ := hit onto
    intro h
    have hz := congrArg (eval (fun u : U×I => Z u.1 u.2)) h
    rw [map_zero] at hz
    change eval _ ((B.map ι*Y*T₀.map ι).det)=0 at hz
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,BDval] at hz
    have hT : (T₀.map ι).map (eval (fun u : U×I => Z u.1 u.2))=T₀ := by
      ext i j
      simp [ι]
    rw [hT] at hz
    change (B*(Y₀+H*Z)*T₀).det=0 at hz
    rw [hZ,hT₀,Matrix.det_one] at hz
    exact one_ne_zero hz
  let W (g : G) := (R g).map ι * (B.map ι*Y) * (C₀ g).map ι
  have Wval (g : G) (z : U×I→F) : (W g).map (eval z)=
      R g*(B*(Y₀+H*Matrix.of (fun u i => z (u,i))))*C₀ g := by
    unfold W
    rw [Matrix.map_mul,Matrix.map_mul,BDval]
    congr 1
    · congr 1
      ext i j
      simp [ι]
    · ext i j
      simp [ι]
  have each (g : G) : ∃ z,Function.Surjective ((W g).map (eval z)).mulVec := by
    obtain ⟨D,hD⟩ := one_slot_iso (R g) (C₀ g) (hR g) (hC g)
    obtain ⟨Z,hZ⟩ := hit D
    refine ⟨fun u => Z u.1 u.2,?_⟩
    rw [Wval]
    change Function.Surjective (R g*(B*(Y₀+H*Z))*C₀ g).mulVec
    rw [hZ,hD]
    intro x
    exact ⟨x,Matrix.one_mulVec _⟩
  obtain ⟨z,hz,hW⟩ := RectangularH3.FirstAxes.SixOne.normalized_common_receiver_open
    W each (mul_ne_zero hD₀ hD₁)
  rw [map_mul] at hz
  have h0 := (mul_ne_zero_iff.mp hz).1
  have h1 := (mul_ne_zero_iff.mp hz).2
  let Z : Matrix U I F := Matrix.of fun u i => z (u,i)
  have hv0 : (Lm*(Y₀+H*Z)).det≠0 := by
    change eval z ((Lm.map ι*Y).det)≠0 at h0
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Yval] at h0
    have hLL : (Lm.map ι).map (eval z)=Lm := by
      ext i j
      simp [ι]
    rwa [hLL] at h0
  have hv1 : (B*(Y₀+H*Z)*T₀).det≠0 := by
    change eval z ((B.map ι*Y*T₀.map ι).det)≠0 at h1
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,BDval] at h1
    have hTT : (T₀.map ι).map (eval z)=T₀ := by
      ext i j
      simp [ι]
    rwa [hTT] at h1
  refine ⟨Z,?_,?_,?_,fun g => ?_⟩
  · rw [Matrix.mul_add,← Matrix.mul_assoc,hAH,Matrix.zero_mul,add_zero]
  · intro x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero hv0
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hxy]
  · intro x
    obtain ⟨y,hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hv1.isUnit)) x
    exact ⟨T₀.mulVec y,(Matrix.mulVec_mulVec _ _ _).trans hy⟩
  · have h := hW g
    rw [Wval] at h
    exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h)

#print axioms reverse_affine_slot_step
end
end RectangularH3.SmallWide.SplitReverse153
