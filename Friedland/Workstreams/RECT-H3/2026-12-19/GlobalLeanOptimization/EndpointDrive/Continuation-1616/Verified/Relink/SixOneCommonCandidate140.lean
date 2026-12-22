import SixOnePivotChart140

/-! Same algebraic representative for the actual one-dimensional normalized
row at every specialization, irrespective of the particular local common-row
witness used to show one receiver is full rank. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
variable {n k l d : ℕ} {J : Type*}

def candidatePartial (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (s v : Fin (n+1) → R) (v₀ : R) (Y : Fin (n+1) → Fin d → R) (a : Fin d) :=
  clearPivotPartial s (pivotCofactor (pivotChart U V i labels E)) v v₀ Y a

theorem candidatePartial_map (U : J → Fin (k+1) → R) (V : J → Fin (l+1) → R)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (s v : Fin (n+1) → R) (v₀ : R) (Y : Fin (n+1) → Fin d → R) (a : Fin d)
    (φ : R →+* S) :
    φ (candidatePartial U V i labels E s v v₀ Y a) =
      candidatePartial (fun j => φ ∘ U j) (fun j => φ ∘ V j) i labels E
        (φ ∘ s) (φ ∘ v) (φ v₀) (fun j => φ ∘ Y j) a := by
  unfold candidatePartial
  rw [clearPivotPartial_map,← pivotChart_map, pivotCofactor_map]

def literalPartial (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (a : Fin d) :=
  ∑ j,(w j/s j)*(v j-v₀)*Y j a

theorem literalPartial_smul (s w v : Fin (n+1) → F) (v₀ : F)
    (Y : Fin (n+1) → Fin d → F) (c : F) (a : Fin d) :
    literalPartial s (c • w) v v₀ Y a = c*literalPartial s w v v₀ Y a := by
  unfold literalPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- In every receiver block, the universal cofactor representative is the
same nonzero multiple of the *actual* normalized row from any nonzero
local pivot-kernel certificate. The scalar is shared across the whole bus. -/
theorem candidatePartial_common_smul (U : J → Fin (k+1) → F) (V : J → Fin (l+1) → F)
    (i : J) (labels : Fin (n+1) → J) (E : Fin n ≃ Fin k ⊕ Fin l)
    (hU : U i 0≠0) (hV : V i 0≠0)
    (hA : LinearIndependent F (fun r => (pivotChart U V i labels E) r))
    (s w : Fin (n+1) → F) (hs : ∀ j,s j≠0) (hw : w≠0)
    (hP : (∃ c : F,linearTarget U labels w=c • U i) ∧
      (∃ c : F,linearTarget V labels w=c • V i)) :
    ∃ C : F,C≠0 ∧ ∀ d (v : Fin (n+1) → F) (v₀ : F)
      (Y : Fin (n+1) → Fin d → F) (a : Fin d),
      candidatePartial U V i labels E s v v₀ Y a=C*literalPartial s w v v₀ Y a := by
  let A := pivotChart U V i labels E
  obtain ⟨_,hspan⟩ := pivotCofactor_spans A hA
  obtain ⟨c,hc⟩ := (hspan w).mp ((pivotChart_kernel_iff U V i labels E hU hV w).mpr hP)
  have hcn : c≠0 := by rintro rfl; simp [hw] at hc
  have hcof : pivotCofactor A=c⁻¹ • w := by rw [hc,smul_smul,inv_mul_cancel₀ hcn,one_smul]
  have hD : (∏ j,s j)≠0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  refine ⟨(∏ j,s j)*c⁻¹,mul_ne_zero hD (inv_ne_zero hcn),?_⟩
  intro d v v₀ Y a
  unfold candidatePartial
  rw [clearPivotPartial_eq _ _ _ _ _ _ hs]
  change (∏ j,s j)*literalPartial s (pivotCofactor A) v v₀ Y a =
    (∏ j,s j)*c⁻¹*literalPartial s w v v₀ Y a
  rw [hcof,literalPartial_smul,mul_assoc]

#print axioms candidatePartial_map
#print axioms candidatePartial_common_smul
end
end RectangularH3.FirstAxes.SixOne
