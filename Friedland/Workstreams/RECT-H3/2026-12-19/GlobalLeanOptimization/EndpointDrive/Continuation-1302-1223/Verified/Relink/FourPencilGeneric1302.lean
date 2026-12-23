import FourV24PencilCorrection1225
import FourPencilNativeFrame1302
import ContactColumns
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
open MvPolynomial
noncomputable section

variable {b k : ℕ} {I : Type*}

/-- The actual P(h1+t h2) pencil, not a separately freely chosen pencil. -/
def pairPencil1302 {K : Type*} [CommRing K]
    (P : Matrix (Fin k) (Fin 2×Fin b) K) (t : K) : Matrix (Fin k) (Fin b) K :=
  fun i j=>P i (0,j)+t*P i (1,j)

theorem pairPencil_map1302 {K L : Type*} [CommRing K] [CommRing L]
    (f : K→+*L) (P : Matrix (Fin k) (Fin 2×Fin b) K) (t : K) :
    (pairPencil1302 P t).map f=pairPencil1302 (P.map f) (f t) := by
  ext i j
  simp [pairPencil1302,Matrix.map_apply]

theorem pairPencil_col1302 (P : Matrix (Fin k) (Fin 2×Fin b) ℂ)
    (t : I→ℂ) (y : I→Fin b→ℂ) (s : I) :
    P *ᵥ (fun j=>pairMatrix1302 t y j s)=pairPencil1302 P (t s) *ᵥ y s := by
  funext i
  change (∑ j : Fin 2×Fin b,P i j*((if j.1=0 then 1 else t s)*y s j.2))=
    ∑ j : Fin b,(P i (0,j)+t s*P i (1,j))*y s j
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp
  ring

theorem pairFrame_range_ker1302 [Fintype I]
    (P : Matrix (Fin k) (Fin 2×Fin b) ℂ) (t : I→ℂ) (y : I→Fin b→ℂ)
    (hcard : Fintype.card I+k=2*b)
    (hP : Function.Surjective P.mulVec)
    (hM : Function.Injective (pairMatrix1302 t y).mulVec)
    (hK : ∀ i, pairPencil1302 P (t i) *ᵥ y i=0) :
    LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker P.mulVecLin := by
  classical
  have hPM : P*pairMatrix1302 t y=0 := by
    ext i j
    have h := congrFun ((pairPencil_col1302 P t y j).trans (hK j)) i
    exact h
  have hle : LinearMap.range (pairMatrix1302 t y).mulVecLin≤LinearMap.ker P.mulVecLin := by
    rintro _ ⟨z,rfl⟩
    change P*ᵥ(pairMatrix1302 t y*ᵥz)=0
    rw [Matrix.mulVec_mulVec,hPM,Matrix.zero_mulVec]
  have h1 : Module.finrank ℂ (LinearMap.range (pairMatrix1302 t y).mulVecLin)=Fintype.card I := by
    have hi : Function.Injective (pairMatrix1302 t y).mulVecLin := hM
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi]
  have h2 : Module.finrank ℂ (LinearMap.range P.mulVecLin)=k := by
    have hs : Function.Surjective P.mulVecLin := hP
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi]
    exact Fintype.card_fin k
  have h3 := P.mulVecLin.finrank_range_add_finrank_ker
  rw [h2,Module.finrank_pi] at h3
  simp [Fintype.card_prod] at h3
  apply Submodule.eq_of_le_of_finrank_le hle
  omega

abbrev PCoords1302 (b k : ℕ) := Fin k×(Fin 2×Fin b)

def rawP1302 (z : PCoords1302 b k→ℂ) : Matrix (Fin k) (Fin 2×Fin b) ℂ := fun i j=>z (i,j)

def polyP1302 (b k : ℕ) : Matrix (Fin k) (Fin 2×Fin b) (MvPolynomial (PCoords1302 b k) ℂ) :=
  fun i j=>X (i,j)

theorem polyP_eval1302 (z : PCoords1302 b k→ℂ) :
    (polyP1302 b k).map (eval z)=rawP1302 z := by
  ext i j
  simp [polyP1302,rawP1302,Matrix.map_apply]

def correctedY1302 (P : Matrix (Fin k) (Fin 2×Fin b) ℂ)
    (e : Fin k↪Fin b) (t : I→ℂ) (y0 : I→Fin b→ℂ) : I→Fin b→ℂ :=
  fun s=>pencilCorrection1225 (pairPencil1302 P (t s)) e (y0 s)

def polyCorrectedY1302 (e : Fin k↪Fin b) (t : I→ℂ) (y0 : I→Fin b→ℂ) :
    I→Fin b→MvPolynomial (PCoords1302 b k) ℂ :=
  fun s=>pencilCorrection1225 (pairPencil1302 (polyP1302 b k) (C (t s))) e (fun j=>C (y0 s j))

theorem polyCorrectedY_eval1302 (e : Fin k↪Fin b) (t : I→ℂ) (y0 : I→Fin b→ℂ)
    (z : PCoords1302 b k→ℂ) :
    ∀ s j, eval z (polyCorrectedY1302 e t y0 s j)=correctedY1302 (rawP1302 z) e t y0 s j := by
  intro s j
  have hh := congrFun (pencilCorrection_map1225 (eval z) (pairPencil1302 (polyP1302 b k) (C (t s))) e (fun j=>C (y0 s j))) j
  rw [pairPencil_map1302,polyP_eval1302,eval_C] at hh
  simpa [polyCorrectedY1302,correctedY1302] using hh

theorem correctedPair_eval1302 (e : Fin k↪Fin b) (t : I→ℂ) (y0 : I→Fin b→ℂ)
    (z : PCoords1302 b k→ℂ) :
    (pairMatrix1302 (fun i=>C (t i)) (polyCorrectedY1302 e t y0)).map (eval z)=
      pairMatrix1302 t (correctedY1302 (rawP1302 z) e t y0) := by
  ext i j
  rcases i with ⟨h,i⟩
  simp only [Matrix.map_apply,pairMatrix1302,map_mul,apply_ite,map_one,eval_C]
  rw [polyCorrectedY_eval1302]

theorem pencil_generic_of_base1302 [Fintype I]
    (P0 : Matrix (Fin k) (Fin 2×Fin b) ℂ) (e : Fin k↪Fin b)
    (t : I→ℂ) (ht : Function.Injective t) (y0 : I→Fin b→ℂ)
    (hcard : Fintype.card I+k=2*b)
    (hP : Function.Surjective P0.mulVec)
    (hI : Function.Injective (pairMatrix1302 t y0).mulVec)
    (hK : ∀ i, pairPencil1302 P0 (t i)*ᵥy0 i=0)
    (hD : ∀ i, ((pairPencil1302 P0 (t i)).submatrix id e).det=1) :
    Contact.Generic (fun z : PCoords1302 b k→ℂ =>
      ∃ y : I→Fin b→ℂ, Function.Injective t ∧ Function.Surjective (rawP1302 z).mulVec ∧
        Function.Injective (pairMatrix1302 t y).mulVec ∧
        LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker (rawP1302 z).mulVecLin) := by
  classical
  let z0 : PCoords1302 b k→ℂ := fun p=>P0 p.1 p.2
  have hz0 : rawP1302 z0=P0 := rfl
  have hb : correctedY1302 P0 e t y0=y0 := by
    funext s
    unfold correctedY1302
    rw [pencilCorrection_fixed1225 _ _ _ (hK s),hD s,one_smul]
  have hGP := Contact.generic_surjective (polyP1302 b k) (by
    refine ⟨z0,?_⟩
    rw [polyP_eval1302,hz0]
    exact hP)
  have hGM := Contact.generic_injective (pairMatrix1302 (fun i=>C (t i)) (polyCorrectedY1302 e t y0)) (by
    refine ⟨z0,?_⟩
    rw [correctedPair_eval1302,hz0,hb]
    exact hI)
  apply (hGP.and hGM).mono
  intro z hz
  obtain ⟨hp,hm⟩:=hz
  rw [polyP_eval1302] at hp
  rw [correctedPair_eval1302] at hm
  refine ⟨correctedY1302 (rawP1302 z) e t y0,ht,hp,hm,?_⟩
  apply pairFrame_range_ker1302 _ _ _ hcard hp hm
  intro i
  exact pencilCorrection_kernel1225 _ _ _

#print axioms pairFrame_range_ker1302
#print axioms pencil_generic_of_base1302
end
end RectangularH3.Four.V24
