import SixOneGenuineArms142
import SixOneClusterCommonLift141
import Target

/-! Convert actual tangent-span witnesses to the literal official
integer-grid witness, and lift a full radial polynomial bank through
its valid nonzero-δ membership certificates. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Submodule Polynomial
noncomputable section
variable {F : Type*} [Field F] {A B C L : Type*} [Fintype L]

abbrev Velocities (F A B C L : Type*) :=
    ((L → A → F) × (L → B → F) × (L → C → F))

def tangentCombo (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    Velocities F A B C L →ₗ[F] TensorCoords F A B C where
  toFun q p := ∑ t,
    (q.1 t p.1 * (y t p.2.1 * z t p.2.2) +
      x t p.1 * (q.2.1 t p.2.1 * z t p.2.2) +
      x t p.1 * (y t p.2.1 * q.2.2 t p.2.2))
  map_add' q q' := by
    funext p
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  map_smul' c q := by
    funext p
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem trueTangentSpan_le_range (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    trueTangentSpan x y z ≤ LinearMap.range (tangentCombo x y z) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ (⟨i,a,rfl⟩ | ⟨i,b,rfl⟩ | ⟨i,c,rfl⟩)
  · refine ⟨(Pi.single i a,0,0),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all
  · refine ⟨(0,Pi.single i b,0),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all
  · refine ⟨(0,0,Pi.single i c),funext fun p => ?_⟩
    simp [tangentCombo,simpleTensor,Pi.single_apply,mul_assoc]
    rw [Finset.sum_eq_single i] <;> simp_all

theorem grid_of_trueTangentSpan {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : trueTangentSpan x y z=⊤) : GridSpan a b c r := by
  apply grid_of_complex
  refine ⟨x,y,z,fun T => ?_⟩
  let T' : TensorCoords ℂ (Fin a) (Fin b) (Fin c) := fun p => T p.1 p.2.1 p.2.2
  have hm : T'∈trueTangentSpan x y z := by rw [h]; exact Submodule.mem_top
  obtain ⟨⟨u,v,w⟩,he⟩ := trueTangentSpan_le_range x y z hm
  refine ⟨u,v,w,fun i j k => ?_⟩
  exact (congrFun he (i,j,k)).symm

theorem grid_of_radial_polynomial_witness {a b c r : ℕ} {S : Type*} [Fintype S]
    (base v : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (M : Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ))
    (h0 : Function.Surjective (M.map (evalRingHom 0)).mulVec)
    (Q : Polynomial ℂ) (hQ : Q.eval 0≠0)
    (hmember : ∀ δ : ℂ,δ≠0 → Q.eval δ≠0 → ∀ j,
      (M.map (evalRingHom δ)).col j ∈
        trueTangentSpan (fun i => radialFactor (base i) (v i) δ) y z) :
    GridSpan a b c r := by
  let Bs : Unit → Matrix (Fin a×Fin b×Fin c) S (Polynomial ℂ) := fun _ => M
  obtain ⟨δ,hδ,hq,hs⟩ := common_cluster_lift Bs (fun _ => h0) Q hQ
  apply grid_of_trueTangentSpan (fun i => radialFactor (base i) (v i) δ) y z
  apply top_unique
  intro w _
  obtain ⟨coeff, hw⟩ := hs () w
  have hw' : (∑ j,coeff j • (M.map (evalRingHom δ)).col j)=w := by
    funext i
    have h := congrFun hw i
    change (∑ j,(M.map (evalRingHom δ)) i j*coeff j)=w i at h
    rw [Finset.sum_apply,← h]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [← hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmember δ hδ hq j)

#print axioms trueTangentSpan_le_range
#print axioms grid_of_trueTangentSpan
#print axioms grid_of_radial_polynomial_witness
end
end RectangularH3.FirstAxes.SixOne
