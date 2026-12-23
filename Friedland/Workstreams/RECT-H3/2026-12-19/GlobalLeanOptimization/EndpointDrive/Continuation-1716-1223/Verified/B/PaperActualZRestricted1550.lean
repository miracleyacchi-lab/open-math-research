import PaperSameZMovement1520
import PaperEnlargedMovement1405
import Mathlib.LinearAlgebra.Dimension.Free

namespace RectangularH3.PaperPencil
open Module LinearMap Matrix Polynomial
noncomputable section
variable {E I J L R X D : Type} [Fintype E] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [Fintype D]

/-- The actual restricted enlarged movement: only the original
P₀ directions, projected into the one enlarged quotient. -/
def paperRestrictedMovement1550
    (P Z : Submodule ℂ (E→ℂ)) (hle : P≤Z)
    (D0 : X→ₗ[ℂ] (P→ₗ[ℂ] (E→ℂ) ⧸ P)) :
    X→ₗ[ℂ] (P→ₗ[ℂ] (E→ℂ) ⧸ Z) where
  toFun x := (P.mapQ Z (LinearMap.id : (E→ℂ)→ₗ[ℂ] (E→ℂ)) hle).comp (D0 x)
  map_add' := by intro x y; ext u; simp
  map_smul' := by intro k x; ext u; simp

/-- The dimension loss occurs already in the restricted map, so
we do not need to presume linearity of an independently chosen
enlarged direction at each input.  The temporary lift uses a
linear retraction; only its rank is used, not physical reachability. -/
theorem paper_restricted_enlarged_bound1550
    (P Z : Submodule ℂ (E→ℂ)) (hle : P≤Z)
    (D0 : X→ₗ[ℂ] (P→ₗ[ℂ] (E→ℂ) ⧸ P))
    (r c w : ℕ) (hpC : finrank ℂ P≤c)
    (hD0 : 1+r*w≤finrank ℂ (LinearMap.range D0)+c*finrank ℂ P) :
    1+r*w≤finrank ℂ (LinearMap.range (paperRestrictedMovement1550 P Z hle D0))+c*finrank ℂ Z := by
  classical
  let incl := Submodule.inclusion hle
  obtain ⟨ret,hret⟩ := incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (by
    intro u v h; exact Subtype.ext (congrArg (fun z : Z=>z.val) h)))
  let red := paperRestrictedMovement1550 P Z hle D0
  let lift : (P→ₗ[ℂ] (E→ℂ) ⧸ Z)→ₗ[ℂ] (Z→ₗ[ℂ] (E→ℂ) ⧸ Z) := {
    toFun x := x.comp ret
    map_add' := by intro f g; ext u; simp
    map_smul' := by intro k f; ext u; simp }
  let DZ := lift.comp red
  have hSame (x : X) (u : P) :
      (P.mapQ Z (LinearMap.id : (E→ℂ)→ₗ[ℂ] (E→ℂ)) hle) (D0 x u)=
        DZ x (Submodule.inclusion hle u) := by
    have h := LinearMap.congr_fun hret u
    change ret (incl u)=u at h
    change _=red x (ret (incl u))
    rw [h]; rfl
  have hr := paper_enlarged_D_bound1405 P Z hle D0 DZ hSame r c w hpC hD0
  have hl : finrank ℂ (LinearMap.range DZ)≤finrank ℂ (LinearMap.range red) := by
    rw [show DZ=lift.comp red from rfl,LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  exact hr.trans (Nat.add_le_add_right hl _)

/-- Actual per-direction compatibility and independent enlarged
tests. The target test values are reached by the genuine same
F(t)/Z(t) motions, not by the auxiliary lift in the rank proof.
This directly consumes the result of paper_actual_enlarged_curve_movement1520
and the original bound (48). -/
theorem paper_actual_enlarged_restricted_tests1550
    (P : Submodule ℂ (E→ℂ)) (T : I→Matrix E L ℂ) (R0 : Matrix E R ℂ)
    (FP : J→P) (hspan : Submodule.span ℂ (Set.range FP)=⊤)
    (hle : P≤LinearMap.ker R0ᵀ.mulVecLin)
    (D0 : X→ₗ[ℂ] (P→ₗ[ℂ] (E→ℂ) ⧸ P))
    (r c w : ℕ) (hpC : finrank ℂ P≤c)
    (hD0 : 1+r*w≤finrank ℂ (LinearMap.range D0)+c*finrank ℂ P)
    (hD : Fintype.card D≤1+r*w-c*finrank ℂ (LinearMap.ker R0ᵀ.mulVecLin))
    (hCurves : ∀ x : X,∃ (F : Matrix E J ℂ[X]) (U : Set ℂ),
      U.Infinite ∧
      (∀j,(F.map (Polynomial.evalRingHom 0)).col j=(FP j).val) ∧
      (∀j,P.mkQ ((F.map (fun q=>q.coeff 1)).col j)=D0 x (FP j)) ∧
      LinearMap.range R0.mulVecLin=⨆i,paperMovingS_i1442 F (T i) 0 ∧
      (∀i t,(((F.map (Polynomial.evalRingHom t))ᵀ*T i)).rank≤
        (((F.map (Polynomial.evalRingHom 0))ᵀ*T i)).rank) ∧
      (∀t∈U,finrank ℂ (⨆i,paperMovingS_i1442 F (T i) t : Submodule ℂ (E→ℂ))≤
        finrank ℂ (⨆i,paperMovingS_i1442 F (T i) 0 : Submodule ℂ (E→ℂ)))) :
    let Z := LinearMap.ker R0ᵀ.mulVecLin
    ∃ test : (Z→ₗ[ℂ] (E→ℂ) ⧸ Z)→ₗ[ℂ] (D→ℂ),
      ∀ v : D→ℂ,∃ x : X, ∃ (F : Matrix E J ℂ[X]) (U : Set ℂ)
        (DZ : Z→ₗ[ℂ] (E→ℂ) ⧸ Z),
        U.Infinite ∧
        (∀j,(F.map (Polynomial.evalRingHom 0)).col j=(FP j).val) ∧
        (∀j,P.mkQ ((F.map (fun q=>q.coeff 1)).col j)=D0 x (FP j)) ∧
        LinearMap.range R0.mulVecLin=⨆i,paperMovingS_i1442 F (T i) 0 ∧
        (∀i t,(((F.map (Polynomial.evalRingHom t))ᵀ*T i)).rank≤
          (((F.map (Polynomial.evalRingHom 0))ᵀ*T i)).rank) ∧
        (∀t∈U,finrank ℂ (⨆i,paperMovingS_i1442 F (T i) t : Submodule ℂ (E→ℂ))≤
          finrank ℂ (⨆i,paperMovingS_i1442 F (T i) 0 : Submodule ℂ (E→ℂ))) ∧
        (∀u,(P.mapQ Z (LinearMap.id : (E→ℂ)→ₗ[ℂ] (E→ℂ)) hle) (D0 x u)=
          DZ (Submodule.inclusion hle u)) ∧ test DZ=v := by
  classical
  let Z := LinearMap.ker R0ᵀ.mulVecLin
  let red := paperRestrictedMovement1550 P Z hle D0
  have hr := paper_restricted_enlarged_bound1550 P Z hle D0 r c w hpC hD0
  change 1+r*w≤finrank ℂ (LinearMap.range red)+c*finrank ℂ Z at hr
  let M := LinearMap.range red
  have hM : finrank ℂ (D→ℂ)≤finrank ℂ M := by
    rw [Module.finrank_pi]
    change Fintype.card D≤finrank ℂ (LinearMap.range red)
    exact hD.trans (Nat.sub_le_iff_le_add.mpr hr)
  let _ : FiniteDimensional ℂ M := LinearMap.finiteDimensional_range red
  let _ : Module.Free ℂ M := Module.Free.of_divisionRing ℂ M
  let b := Module.finBasis ℂ M
  let f : D↪Fin (finrank ℂ M) := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Module.finrank_pi] using hM))
  let test0 : M→ₗ[ℂ] (D→ℂ) := LinearMap.pi fun d=>b.coord (f d)
  have hReadExists : ∃ read : (P→ₗ[ℂ] (E→ℂ) ⧸ Z)→ₗ[ℂ] M,
      read.comp M.subtype = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K:=ℂ) (V:=↥M)
      (V':=(P→ₗ[ℂ] (E→ℂ) ⧸ Z)) M.subtype M.ker_subtype
  obtain ⟨read,hRead⟩ := hReadExists
  let restr : (Z→ₗ[ℂ] (E→ℂ) ⧸ Z)→ₗ[ℂ] (P→ₗ[ℂ] (E→ℂ) ⧸ Z) := {
    toFun f := f.comp (Submodule.inclusion hle)
    map_add' := by intro a b; ext u; simp
    map_smul' := by intro k a; ext u; simp }
  let test := test0.comp (read.comp restr)
  refine ⟨test,?_⟩
  intro v
  let w := Function.extend f v (fun _=>0)
  let y := b.equivFun.symm w
  have hTest0 : test0 y=v := by
    funext d
    change b.coord (f d) (b.equivFun.symm w)=v d
    rw [Basis.coord_equivFun_symm]
    exact f.injective.extend_apply v (fun _=>0) d
  obtain ⟨x,hx⟩ : ∃x,red x=y.val := y.property
  obtain ⟨F,U,hU,hF0,h1,hR,hArank,hSmax⟩ := hCurves x
  obtain ⟨DZ,hFZ,hDZ⟩ := paper_actual_enlarged_curve_movement1520 F T R0 hR hArank U hU hSmax
  have hSame : red x=restr DZ := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨j,rfl⟩
    have hh := hDZ j
    have he : (⟨(F.map (Polynomial.evalRingHom 0)).col j,hFZ j⟩ : Z)=
        Submodule.inclusion hle (FP j) := Subtype.ext (hF0 j)
    rw [he] at hh
    change (P.mapQ Z (LinearMap.id : (E→ℂ)→ₗ[ℂ] (E→ℂ)) hle) (D0 x (FP j))=
      DZ (Submodule.inclusion hle (FP j))
    rw [hh,←h1 j]
    rfl
  refine ⟨x,F,U,DZ,hU,hF0,h1,hR,hArank,hSmax,?_,?_⟩
  · intro u
    exact LinearMap.congr_fun hSame u
  · change test0 (read (restr DZ))=v
    rw [←hSame,hx,show read y.val=y from LinearMap.congr_fun hRead y]
    exact hTest0

#print axioms paper_restricted_enlarged_bound1550
#print axioms paper_actual_enlarged_restricted_tests1550
end
end RectangularH3.PaperPencil
