import PaperActualEnlargedFrame1442
import PaperEnlargedJetRead1442
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Polynomial RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
noncomputable section

/-- The transpose kernel is fixed by the actual primal span. This
guarantees that the same base Z does not depend on a particular
choice of polynomial frame for the primal S_i. -/
theorem paper_same_span_transpose_ker1520
    {E A B : Type} [Fintype E] [Fintype A] [Fintype B]
    (M : Matrix E A ℂ) (N : Matrix E B ℂ)
    (h : LinearMap.range M.mulVecLin=LinearMap.range N.mulVecLin) :
    LinearMap.ker Mᵀ.mulVecLin=LinearMap.ker Nᵀ.mulVecLin := by
  classical
  have mem {J : Type} [Fintype J] (V : Matrix E J ℂ) (x : E→ℂ) :
      x∈LinearMap.ker Vᵀ.mulVecLin ↔
      ∀ y∈LinearMap.range V.mulVecLin,x⬝ᵥy=0 := by
    constructor
    · intro hx y hy
      obtain ⟨v,rfl⟩ := hy
      have he : x ᵥ* V=0 := by
        simpa [Matrix.vecMul_transpose] using LinearMap.mem_ker.mp hx
      change x⬝ᵥ(V*ᵥv)=0
      rw [Matrix.dotProduct_mulVec,he,zero_dotProduct]
    · intro hx
      apply LinearMap.mem_ker.mpr
      funext j
      have hh := hx (V*ᵥPi.single j 1) (show V*ᵥPi.single j 1∈LinearMap.range V.mulVecLin from ⟨_,rfl⟩)
      rw [Matrix.dotProduct_mulVec] at hh
      rw [dotProduct_single_one] at hh
      change (Vᵀ*ᵥx) j=0
      simpa only [←Matrix.vecMul_transpose,Matrix.transpose_transpose] using hh
  ext x
  rw [mem M,mem N,h]

/-- Exactly the per-curve input for (48): the given physical F curve
with its literal original T_i has enlarged Z(t)=ann(span S_i(t)).
Use the actual base spanning matrix R₀ (independent of the curve)
and derive its true movement on each original F label.  The result
is a lambda-free linear Z movement; it is not chosen independently. -/
theorem paper_actual_enlarged_curve_movement1520
    {E I J L P : Type} [Fintype E] [Fintype I] [Fintype J] [Fintype L] [Fintype P]
    (F : Matrix E J ℂ[X]) (T : I→Matrix E L ℂ) (R₀ : Matrix E P ℂ)
    (hR : LinearMap.range R₀.mulVecLin=⨆i,paperMovingS_i1442 F (T i) 0)
    (hArank : ∀ i t,
      (((F.map (Polynomial.evalRingHom t))ᵀ*T i)).rank≤
      (((F.map (Polynomial.evalRingHom 0))ᵀ*T i)).rank)
    (U : Set ℂ) (hU : U.Infinite)
    (hSmax : ∀t∈U,
      finrank ℂ (⨆i,paperMovingS_i1442 F (T i) t : Submodule ℂ (E→ℂ))≤
      finrank ℂ (⨆i,paperMovingS_i1442 F (T i) 0 : Submodule ℂ (E→ℂ))) :
    let Z₀ := LinearMap.ker R₀ᵀ.mulVecLin
    ∃ DZ : Z₀→ₗ[ℂ] (E→ℂ) ⧸ Z₀,
      ∃ hF : ∀j,(F.map (Polynomial.evalRingHom 0)).col j∈Z₀,
      ∀ j,DZ ⟨(F.map (Polynomial.evalRingHom 0)).col j,hF j⟩ =
        Z₀.mkQ ((F.map (fun p=>p.coeff 1)).col j) := by
  classical
  dsimp only
  let Z₀ := LinearMap.ker R₀ᵀ.mulVecLin
  obtain ⟨m,n,S,Z,q,hq0,hZ⟩ := paper_actual_enlarged_frame1442 F T hArank U hU hSmax
  have hBase := hZ 0 hq0
  have hker : LinearMap.ker (S.map (Polynomial.evalRingHom 0))ᵀ.mulVecLin=Z₀ :=
    paper_same_span_transpose_ker1520 _ _ (hBase.1.trans hR.symm)
  have hZ0 : LinearMap.range (Z.map (Polynomial.evalRingHom 0)).mulVecLin=Z₀ :=
    hBase.2.1.trans hker
  obtain ⟨I',J',hJ',er,ec,hPivot⟩ := actual_matrix_rank_coordinate_pivot
    (Z.map (Polynomial.evalRingHom 0)) n hBase.2.2.2
  let ec' : Fin n ≃ Fin n := Equiv.ofBijective (fun j=>ec (.inl j))
    (ec.injective.comp Sum.inl_injective).bijective_of_finite
  let pivot : Fin n ↪ E := ⟨fun j=>er (.inl j),er.injective.comp Sum.inl_injective⟩
  let A : Matrix E (Fin n) ℂ[X] := Z.submatrix _root_.id ec'
  have hApiv : ((A.map (Polynomial.evalRingHom 0)).submatrix pivot _root_.id).det≠0 := hPivot
  have hrange (t : ℂ) :
      LinearMap.range (A.map (Polynomial.evalRingHom t)).mulVecLin=
      LinearMap.range (Z.map (Polynomial.evalRingHom t)).mulVecLin := by
    rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    congr 1
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨ec' j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨ec'.symm j,by ext i; simp [A]⟩
  let A0 := A.map (Polynomial.evalRingHom 0)
  let A1 := A.map (fun p=>p.coeff 1)
  have hA0 : LinearMap.range A0.mulVecLin=Z₀ := (hrange 0).trans hZ0
  let read : (Fin n→ℂ)→ₗ[ℂ] Z₀ := A0.mulVecLin.codRestrict Z₀ (fun v=>by
    rw [←hA0]
    exact ⟨v,rfl⟩)
  have hr : LinearMap.range read=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro u
    have hu : u.val∈LinearMap.range A0.mulVecLin := hA0.symm ▸ u.property
    obtain ⟨v,hv⟩ := hu
    exact ⟨v,Subtype.ext hv⟩
  obtain ⟨sec,hsec⟩ := read.exists_rightInverse_of_surjective hr
  let DZ := (Z₀.mkQ.comp A1.mulVecLin).comp sec
  have hF (j : J) : (F.map (Polynomial.evalRingHom 0)).col j∈Z₀ := by
    rw [←hZ0]
    apply hBase.2.2.1
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  have hq : q≠0 := by intro h; exact hq0 (by rw [h,Polynomial.eval_zero])
  let V := Set.univ\{t | Polynomial.IsRoot q t}
  have hV : V.Infinite := Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hq)
  refine ⟨DZ,hF,?_⟩
  intro j
  let u : Z₀ := ⟨(F.map (Polynomial.evalRingHom 0)).col j,hF j⟩
  let c := sec u
  have hc : A0*ᵥc=fun i=>(F i j).eval 0 := by
    exact congrArg Subtype.val (LinearMap.congr_fun hsec u)
  have hContain (t : ℂ) (ht : t∈V) : ∃ v : Fin n→ℂ,
      (A.map (Polynomial.evalRingHom t))*ᵥv=fun i=>(F i j).eval t := by
    have he : q.eval t≠0 := ht.2
    have hx : (F.map (Polynomial.evalRingHom t)).col j∈
        LinearMap.range (A.map (Polynomial.evalRingHom t)).mulVecLin := by
      rw [hrange t]
      apply (hZ t he).2.2.1
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact hx
  obtain ⟨w,hw⟩ := paper_poly_span_jet_compatible1442 A (F.col j) pivot hApiv V hV hContain c hc
  have hw' : (fun i=>(F i j).coeff 1)-A1*ᵥc∈Z₀ := by
    rw [←hA0]
    refine ⟨w,?_⟩
    exact hw
  have he : Z₀.mkQ ((fun i=>(F i j).coeff 1)-A1*ᵥc)=0 := by
    have hk : (fun i=>(F i j).coeff 1)-A1*ᵥc∈LinearMap.ker Z₀.mkQ := by
      simpa only [Submodule.ker_mkQ] using hw'
    exact LinearMap.mem_ker.mp hk
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

#print axioms paper_same_span_transpose_ker1520
#print axioms paper_actual_enlarged_curve_movement1520
end
end RectangularH3.PaperPencil
