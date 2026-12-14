import RectOpen
import AntiProject
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathPencil PathDimensions LinearMap Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {l s d t : ℕ}
def zeroOut (Y : Out l s → ℂ) (i j : ℕ) :=
  if hi : i< l then if hj : j≤ s then Y (⟨i,hi⟩,⟨j,by omega⟩) else 0 else 0

def readDiag (l s d : ℕ) : (Out l s → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := projectAt d (zeroOut Y)
  map_add' Y Z := by
    have h i j : zeroOut (Y+Z) i j=zeroOut Y i j+zeroOut Z i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,mul_add,sum_add_distrib]
  map_smul' a Y := by
    have h i j : zeroOut (a • Y) i j=a*zeroOut Y i j := by
      simp only [zeroOut];split_ifs <;> simp
    simp only [projectAt,h,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intros
    ring

theorem read_kills (hs : s≤ d) (hl : d< l) :
    (readDiag l s d).comp (pair l s).mulVecLin=0 := by
  apply LinearMap.ext
  intro X
  change projectAt d (zeroOut ((pair l s).mulVec X))=0
  calc
    _ = projectAt d (pathImage (pad l s X)) := by
      apply project_at_congr
      intro i j hij
      have hi : i< l := by omega
      unfold zeroOut
      rw [dif_pos hi]
      by_cases hj : j≤ s
      · rw [dif_pos hj,action];rfl
      rw [dif_neg hj,pathImage,if_neg (show j≠0 by omega)]
      rw [pad_supported l s X i j (Or.inr (by omega)),
          pad_supported l s X (i+1) (j-1) (Or.inr (by omega)),zero_add]
    _ = 0 := (project_at_path d (pad l s X)).trans
      (pad_supported l s X 0 d (Or.inr hs))

def gapOne (t : ℕ) : ℂ →ₗ[ℂ] ker (pair t (t+1)).mulVecLin :=
  (toKernel t (t+1)).comp (LinearMap.pi fun _ => LinearMap.id)
theorem endpoint_values (x : ℂ) (j : Fin (t+1)) :
    (gapOne t x).val (Fin.last t,j)=if j.val=0 then (-1:ℂ)^t*x else 0 := by
  change lift t (t+1) (fun _ => x) t j.val = _
  unfold lift paddedParameter
  by_cases h : j.val=0
  · simp [h]
  simp [h]

def deltaBlock (l s t : ℕ) (C V : ℕ → ℂ) :
    (In t (t+1) → ℂ) →ₗ[ℂ] (Out l s → ℂ) where
  toFun X u := endpointRepair t C V (X (Fin.last t,0)) u.1.val u.2.val
  map_add' X Y := by
    funext u
    simp only [Pi.add_apply, endpointRepair]; ring
  map_smul' a X := by
    funext u
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,endpointRepair];ring

theorem projected_delta (hl : d< l) (t : ℕ) (C V : ℕ → ℂ)
    (hV : ∀ j, s< j → V j=0) (x : ℂ) :
    readDiag l s d (deltaBlock l s t C V (gapOne t x).val)=anti d C V*x := by
  change projectAt d (zeroOut _) = _
  refine Eq.trans (project_at_congr ?_) (project_endpoint t d C V x)
  intro i j hij
  unfold zeroOut
  rw [dif_pos (show i< l by omega)]
  by_cases hj : j≤ s
  · rw [dif_pos hj]
    change endpointRepair t C V ((gapOne t x).val (Fin.last t,0)) i j = _
    simp [endpoint_values]
  rw [dif_neg hj,endpointRepair,hV j (by omega),mul_zero]

#print axioms read_kills
#print axioms endpoint_values
#print axioms projected_delta
end
end ResearchVerification.Friedland.RectH2.Chain
