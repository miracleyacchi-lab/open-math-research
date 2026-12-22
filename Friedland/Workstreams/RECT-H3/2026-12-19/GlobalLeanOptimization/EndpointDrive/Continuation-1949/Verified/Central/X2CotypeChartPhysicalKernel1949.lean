import X2CotypeOwnerKernelOnRankOpen1858
import X2CotypeOwnerFrameRange1858
import X2CotypeNativeGuard1444
import X2CotypeActualBanks1949

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {G J₀ : Type} {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

/-- At actual full-rank ambient and cofactor banks, the native
kernel is forced. The true quotient kernel is that same
neighboring owner's plane, not a new arbitrary auxiliary projection. -/
theorem x2_cotype_chart_physical_kernel1949
    (next out : G → G) (star : ∀u,Q u ⊕ T u)
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u)
    (ha : ∀u,Fintype.card (A u) = m u + m (next u) - b)
    (t : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let x := t ∘ Sum.inl
    let Pnext := fun u => cotypeNeighborQuot1702 x (next u)
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let NB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (next u))).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (out u))).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (Own u).map (eval x)
    let Rec := decodeNative0203 (x2CotypeNativeChart1444 star e NB OB MB t)
    let U := fun u => (cotypeOwnerEval1352 x u).mulVecLin.range
    (∀u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) →
    (∀u,U u ⊔ U (next u) = ⊤) →
    (∀u,U u ⊔ U (out u) = ⊤) →
    (∀u,(cotypeOwnerSource1444 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) →
    (∀u,Function.Injective (nativeFullY0203 (Rec.donor u))) →
    NativeKernelCondition0203 Rec Pnext := by
  intro x Pnext Own NB OB MB Rec U hi hn ho hs hy u
  obtain ⟨hm,hU,hNext,hOut,hp⟩ := x2_cotype_actual_banks1949 x u (next u) (out u) hi (hn u) (ho u)
  have hNB : (NB x u).mulVecLin.range ≤ (Pnext u).ker := by
    rw [hNext,hp]
    exact inf_le_right
  have hrN : (NB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
    rw [hNext,hm]
    exact inf_le_left
  have hrO : (OB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
    rw [hOut,hm]
    exact inf_le_left
  have hd : finrank ℂ (MB x u).mulVecLin.range = Fintype.card (F u) := by
    rw [hm,hU,hc]
  have ht : (MB x u).mulVecLin.range ⊔ (Pnext u).ker = ⊤ := by
    rw [hm,hp]
    exact hn u
  have hA : Fintype.card (A u) = Fintype.card (F u) + finrank ℂ (Pnext u).ker - Fintype.card (Fin b) := by
    rw [hc,hp,hU,Fintype.card_fin]
    exact ha u
  let v := fun j => t (.inr ⟨u,j⟩)
  exact x2_cotype_owner_kernel_rank_open1858 v (star u) (e u) (NB x u) (OB x u) (MB x u)
    (Pnext u) hNB (hs u) hd ht hA (hy u)
    (x2_cotype_owner_frame_range1858 v (star u) (e u) (NB x u) (OB x u) (MB x u) hrN hrO)

#print axioms x2_cotype_chart_physical_kernel1949
end RectangularH3.X2
