import SixOneFrameParam146
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Pi

/-! Polynomial square-frame chart. A genuine quotient and its actual kernel
basis lift to the same square frame, with quotient off by only its nonzero
determinant. A new scalar coordinate may absorb that scaling, avoiding
non-polynomial inverses throughout common rank-open arguments. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped Matrix
open Matrix
noncomputable section
variable {B U V R S F : Type*}
variable (e : B ≃ U ⊕ V)

def chartOwner (G : Matrix B B R) : Matrix B U R :=
  G.submatrix id (e.symm ∘ Sum.inl)

def chartTarget [CommRing R] [Fintype B] [DecidableEq B] (G : Matrix B B R) :
    Matrix V B R :=
  G.adjugate.submatrix (e.symm ∘ Sum.inr) id

theorem chart_map [CommRing R] [CommRing S] [Fintype B] [DecidableEq B]
    (G : Matrix B B R) (φ : R→+* S) :
    chartOwner e (G.map φ)=(chartOwner e G).map φ ∧
      chartTarget e (G.map φ)=(chartTarget e G).map φ := by
  constructor
  · rfl
  · unfold chartTarget
    have ha : (G.map φ).adjugate=G.adjugate.map φ := (RingHom.map_adjugate φ G).symm
    rw [ha]
    rfl

variable [Field F]

def chartReindex : (B→F) ≃ₗ[F] (U ⊕ V→F) where
  toFun x j := x (e.symm j)
  invFun x b := x (e b)
  left_inv x := funext fun b => congrArg x (e.symm_apply_apply b)
  right_inv x := funext fun j => congrArg x (e.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def chartSplit : (B→F) ≃ₗ[F] ((U→F) × (V→F)) :=
  chartReindex e ≪≫ₗ LinearEquiv.sumArrowLequivProdArrow U V F F

theorem chartSplit_fst (x : B→F) (u : U) :
    (chartSplit e x).1 u=x (e.symm (.inl u)) := rfl

theorem chartSplit_snd (x : B→F) (v : V) :
    (chartSplit e x).2 v=x (e.symm (.inr v)) := rfl

variable [DecidableEq B] [DecidableEq U]

theorem chartSplit_single_inl (u : U) :
    chartSplit e (Pi.single (e.symm (.inl u)) (1:F))=(Pi.single u 1,0) := by
  classical
  apply Prod.ext <;> funext k
  · rw [chartSplit_fst]
    simp [Pi.single_apply]
  · rw [chartSplit_snd]
    simp

variable [Fintype B] [Fintype U]

theorem square_chart_witness
    (P : Matrix V B F) (hP : Function.Surjective P.mulVec)
    (Y : (U→F) ≃ₗ[F] LinearMap.ker P.mulVecLin) :
    ∃ G : Matrix B B F, G.det≠0 ∧
      chartOwner e G = LinearMap.toMatrix' ((LinearMap.ker P.mulVecLin).subtype.comp Y.toLinearMap) ∧
      chartTarget e G = G.det • P := by
  obtain ⟨E,hE,hY⟩ := frame_projection_func P.mulVecLin hP Y
  let L := (chartSplit e) ≪≫ₗ E
  let A := LinearMap.toMatrix' L.toLinearMap
  let Ai := LinearMap.toMatrix' L.symm.toLinearMap
  have hs : Function.Surjective A.mulVec := by
    intro y
    refine ⟨L.symm y,?_⟩
    change A.toLin' (L.symm y)=y
    rw [Matrix.toLin'_toMatrix']
    exact L.apply_symm_apply y
  have hdet : A.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)).ne_zero
  refine ⟨A,hdet,?_ ,?_⟩
  · ext b u
    change A b (e.symm (.inl u)) =
      (LinearMap.toMatrix' ((LinearMap.ker P.mulVecLin).subtype.comp Y.toLinearMap)) b u
    unfold A
    rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
    change E (chartSplit e (Pi.single (e.symm (.inl u)) 1)) b=(Y (Pi.single u 1)).val b
    rw [chartSplit_single_inl,hY]
  · have hAAi : A*Ai=1 := by
      apply Matrix.toLin'.injective
      unfold A Ai
      rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
      apply LinearMap.ext
      intro x
      exact LinearEquiv.apply_symm_apply L x
    have hadj : A.adjugate=A.det • Ai := by
      calc
        A.adjugate = A.adjugate*1 := (mul_one _).symm
        _ = A.adjugate*(A*Ai) := by rw [hAAi]
        _ = A.det • Ai := by rw [← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
    have hp : Ai.submatrix (e.symm ∘ Sum.inr) id=P := by
      ext v b
      change Ai (e.symm (.inr v)) b=P v b
      unfold Ai
      rw [LinearMap.toMatrix'_apply]
      change (chartSplit e).symm (E.symm (Pi.single b 1)) (e.symm (.inr v))=P v b
      have hcoord := chartSplit_snd e ((chartSplit e).symm (E.symm (Pi.single b (1:F)))) v
      rw [LinearEquiv.apply_symm_apply] at hcoord
      rw [← hcoord]
      have hh := DFunLike.congr_fun hE (Pi.single b (1:F))
      change P.mulVec (Pi.single b (1:F))=(E.symm (Pi.single b (1:F))).2 at hh
      rw [← hh]
      simp
    ext v b
    change A.adjugate (e.symm (.inr v)) b=A.det*P v b
    rw [hadj]
    change A.det*Ai (e.symm (.inr v)) b=A.det*P v b
    exact congrArg (fun z : F => A.det*z) (congrFun (congrFun hp v) b)

#print axioms chart_map
#print axioms square_chart_witness
end
end RectangularH3.FirstAxes.SixOne
