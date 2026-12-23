import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import EvenDivisorOrdinaryDrop1405
import ContactColumns
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

abbrev NormalRaw1442 (N l B:ℕ):= (Fin N×Fin l) ⊕ (Fin N×Fin B)
def normalRawZ1442 {N l B:ℕ} (p:NormalRaw1442 N l B→ℂ) (i:Fin N) : Fin l→ℂ :=
  fun j=>p (.inl (i,j))
def normalRawY1442 {N l B:ℕ} (p:NormalRaw1442 N l B→ℂ) (i:Fin N) : Fin B→ℂ :=
  fun j=>p (.inr (i,j))
def normalPolyZ1442 (N l B:ℕ) (i:Fin N) : Fin l→MvPolynomial (NormalRaw1442 N l B) ℂ :=
  fun j=>X (.inl (i,j))
def normalPolyY1442 (N l B:ℕ) (i:Fin N) : Fin B→MvPolynomial (NormalRaw1442 N l B) ℂ :=
  fun j=>X (.inr (i,j))

abbrev Form1442 (l k:ℕ):=(Fin l→ℂ)→ₗ[ℂ](Fin k→ℂ)

instance freeFormSub1442 {l k:ℕ} (D:Submodule ℂ (Form1442 l k)) : Module.Free ℂ D := Module.Free.of_divisionRing ℂ D

def prefixNormalMap1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k))
    (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (z:Fin N→Fin l→ℂ) (y:Fin N→Fin B→ℂ) (j:ℕ) :
    D→ₗ[ℂ](Fin N×Fin 2→ℂ) where
  toFun F r:=if r.1.val<j then dotProduct (F.val (z r.1))
    (if r.2=0 then P (y r.1) else Q (y r.1)) else 0
  map_add' F G:=by
    funext r
    by_cases h:r.1.val<j
    · simp [h,LinearMap.add_apply,add_dotProduct]
    · simp [h]
  map_smul' a F:=by
    funext r
    by_cases h:r.1.val<j
    · simp [h,LinearMap.smul_apply,smul_dotProduct]
    · simp [h]

/-- The coefficient matrix of exactly the preceding two ordinary tests,
with zeros for the not-yet-processed slots. It is polynomial in all
original extra-point coordinates, not in independently chosen minors. -/
def prefixNormalPoly1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k))
    (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ)) (j:ℕ) :
    Matrix (Fin N×Fin 2) (Fin (Module.finrank ℂ D))
      (MvPolynomial (NormalRaw1442 N l B) ℂ) :=
  fun r u=>if r.1.val<j then dotProduct
      (((Module.finBasis ℂ D u).val.toMatrix').map C *ᵥ normalPolyZ1442 N l B r.1)
      (((if r.2=0 then P else Q).toMatrix').map C *ᵥ normalPolyY1442 N l B r.1)
    else 0

theorem prefixNormalPoly_read1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (j:ℕ) (p:NormalRaw1442 N l B→ℂ) (r:Fin N×Fin 2)
    (u:Fin (Module.finrank ℂ D)) :
    ((prefixNormalPoly1442 D P Q j).map (eval p)) r u=
      prefixNormalMap1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j
        (Module.finBasis ℂ D u) r := by
  change eval p (prefixNormalPoly1442 D P Q j r u)=
    if r.1.val<j then dotProduct ((Module.finBasis ℂ D u).val (normalRawZ1442 p r.1))
      (if r.2=0 then P (normalRawY1442 p r.1) else Q (normalRawY1442 p r.1)) else 0
  unfold prefixNormalPoly1442
  by_cases h:r.1.val<j
  · rw [if_pos h,if_pos h]
    -- evaluate the two matrix-vector factors before taking their scalar product
    rw [RingHom.map_dotProduct]
    have hM (A:Matrix (Fin k) (Fin l) ℂ) : (A.map C).map (eval p)=A := by
      ext i a
      simp only [Matrix.map_apply,eval_C]
    have hN (A:Matrix (Fin k) (Fin B) ℂ) : (A.map C).map (eval p)=A := by
      ext i a
      simp only [Matrix.map_apply,eval_C]
    have hz : (eval p) ∘ normalPolyZ1442 N l B r.1 = normalRawZ1442 p r.1 := by
      funext a;simp [normalRawZ1442,normalPolyZ1442]
    have hy : (eval p) ∘ normalPolyY1442 N l B r.1 = normalRawY1442 p r.1 := by
      funext a;simp [normalRawY1442,normalPolyY1442]
    have hA : (eval p) ∘ (((Module.finBasis ℂ D u).val.toMatrix').map C *ᵥ normalPolyZ1442 N l B r.1) =
        (Module.finBasis ℂ D u).val (normalRawZ1442 p r.1) := by
      funext i
      simp only [Function.comp_apply]
      rw [RingHom.map_mulVec,hM,hz,LinearMap.toMatrix'_mulVec]
    have hB : (eval p) ∘ (((if r.2=0 then P else Q).toMatrix').map C *ᵥnormalPolyY1442 N l B r.1) =
        (if r.2=0 then P else Q) (normalRawY1442 p r.1) := by
      funext i
      simp only [Function.comp_apply]
      rw [RingHom.map_mulVec,hN,hy,LinearMap.toMatrix'_mulVec]
    rw [hA,hB]
    split_ifs <;> rfl
  · rw [if_neg h,map_zero,if_neg h]

#print axioms prefixNormalMap1442
#print axioms prefixNormalPoly_read1442
end
end RectangularH3.EvenDivisor
