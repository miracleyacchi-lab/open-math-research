import SixOneCommonCandidate140
import Mathlib.LinearAlgebra.Span.Basic

/-! Literal B/C arms at the same radial source and honest cancellation of
the two full-target ordinary directions during the partial ε scaling. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Submodule
noncomputable section
variable {F : Type*} [Field F] {A B C L J : Type*}

abbrev TensorCoords (F A B C : Type*) := A×B×C → F

def simpleTensor (x : A → F) (y : B → F) (z : C → F) : TensorCoords F A B C :=
  fun ijk => x ijk.1 * y ijk.2.1 * z ijk.2.2

def trueTangentSpan (x : L → A → F) (y : L → B → F) (z : L → C → F) :
    Submodule F (TensorCoords F A B C) :=
  span F {r | (∃ i a,r=simpleTensor a (y i) (z i)) ∨
    (∃ i b,r=simpleTensor (x i) b (z i)) ∨ (∃ i c,r=simpleTensor (x i) (y i) c)}

def radialFactor (base v : A → F) (δ : F) : A → F := base+δ • v

theorem radial_BC_difference (base : A → F) (vᵢ vⱼ : A → F)
    (yj : B → F) (zi : C → F) (δ : F) :
    simpleTensor (radialFactor base vⱼ δ) yj zi -
      simpleTensor (radialFactor base vᵢ δ) yj zi =
        δ • simpleTensor (vⱼ-vᵢ) yj zi := by
  funext p
  simp only [simpleTensor,radialFactor,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The genuine radial row is in the actual tangent span for δ≠0: it is
the difference of the C-arm at j and the B-arm at i, divided by δ. -/
theorem radial_BC_member (base v : L → A → F) (y : L → B → F) (z : L → C → F)
    (i j : L) (hb : base j=base i) {δ : F} (hδ : δ≠0) :
    simpleTensor (v j-v i) (y j) (z i) ∈
      trueTangentSpan (fun l => radialFactor (base l) (v l) δ) y z := by
  let W := trueTangentSpan (fun l => radialFactor (base l) (v l) δ) y z
  have hC : simpleTensor (radialFactor (base j) (v j) δ) (y j) (z i) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inr ⟨j,z i,rfl⟩))
  have hB : simpleTensor (radialFactor (base i) (v i) δ) (y j) (z i) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inl ⟨i,y j,rfl⟩))
  have hm := W.sub_mem hC hB
  rw [hb,radial_BC_difference] at hm
  have h' := W.smul_mem δ⁻¹ hm
  rwa [smul_smul,inv_mul_cancel₀ hδ,one_smul] at h'

variable {n d k l : ℕ}

def weightedFull (s w : Fin (n+1) → F) (Y : Fin (n+1) → Fin k → F) (a : Fin k) :=
  ∑ j,(w j/s j)*(s j*Y j a)

def weightedPartialEps (s w v : Fin (n+1) → F) (v₀ ε : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :=
  ∑ j,(w j/s j)*(ε*v j-ε*v₀)*Y j a

theorem weightedFull_exact (s w : Fin (n+1) → F) (hs : ∀ j,s j≠0)
    (U : J → Fin (k+1) → F) (labels : Fin (n+1) → J) :
    weightedFull s w (U ∘ labels)=linearTarget U labels w := by
  funext a
  unfold weightedFull linearTarget
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,div_mul_cancel₀ _ (hs j)]
  rfl

theorem weightedPartialEps_exact (s w v : Fin (n+1) → F) (v₀ ε : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :
    weightedPartialEps s w v v₀ ε Y a=ε*literalPartial s w v v₀ Y a := by
  unfold weightedPartialEps literalPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For the actual chart kernel, the two full components of the weighted
genuine differences are exactly ordinary multiples; removing them leaves
just the scaled literal partial row. No common-ones specialization is
used in the identity. -/
theorem true_full_partial_normalization
    (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F) (i : J)
    (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0)
    (s w v : Fin (n+1) → F) (hs : ∀ j,s j≠0)
    (hw : (pivotChart U V i labels E).mulVec w=0)
    (v₀ ε : F) (Y : Fin (n+1) → Fin d → F) :
    ∃ c₀ c₁ : F,
      weightedFull s w (U ∘ labels)-c₀ • U i=0 ∧
      weightedFull s w (V ∘ labels)-c₁ • V i=0 ∧
      (∀ a,weightedPartialEps s w v v₀ ε Y a=ε*literalPartial s w v v₀ Y a) := by
  obtain ⟨⟨c₀,h₀⟩,⟨c₁,h₁⟩⟩ := (pivotChart_kernel_iff U V i labels E hU hV w).mp hw
  refine ⟨c₀,c₁,?_,?_,weightedPartialEps_exact s w v v₀ ε Y⟩
  · rw [weightedFull_exact s w hs,h₀,sub_self]
  · rw [weightedFull_exact s w hs,h₁,sub_self]

#print axioms radial_BC_member
#print axioms true_full_partial_normalization
end
end RectangularH3.FirstAxes.SixOne
