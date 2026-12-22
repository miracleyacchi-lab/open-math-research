import X2MixedOwnerKernel0338
import X2MixedOwnerOutKernel0450
import X2CotypeActualBanks1949

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {G J₀ : Type} {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (OC u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

/-- At actual full-rank ambient and cofactor banks, the native
kernel is forced. The true quotient kernel is that same
neighboring owner's plane, not a new arbitrary auxiliary projection. -/
theorem x2_mixed_chart_out_kernel0450
    (next out : G → G) (star : ∀u,Option (Q u ⊕ T u))
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u)
    (ha : ∀u,Fintype.card (D u⊕OC u) = m u + m (out u) - b)
    (t : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let x := t ∘ Sum.inl
    let Pout := fun u => cotypeNeighborQuot1702 x (out u)
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let NB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (next u))).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (out u))).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (Own u).map (eval x)
    let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let U := fun u => (cotypeOwnerEval1352 x u).mulVecLin.range
    (∀u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) →
    (∀u,U u ⊔ U (next u) = ⊤) →
    (∀u,U u ⊔ U (out u) = ⊤) →
    (∀u,(x2MixedOwnerSource0338 (fun j => t (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) →
    (∀u,Function.Injective (nativeFullY0203 (Rec.donor u))) →
    ∀u,((Pout u).comp (nativeFullY0203 (Rec.donor u))).ker =
      span ℂ (Set.range fun j : D u⊕OC u =>
        (x2MixedOwnerSource0338 (fun l=>t (.inr ⟨u,l⟩)) (star u) (e u)).col
          ((e u).symm (.inr (.inl j)))) := by
  intro x Pout Own NB OB MB Rec U hi hn ho hs hy u
  obtain ⟨hm,hU,hOut,hNext,hp⟩ := x2_cotype_actual_banks1949 x u (out u) (next u) hi (ho u) (hn u)
  have hOB : (OB x u).mulVecLin.range ≤ (Pout u).ker := by
    rw [hOut,hp]
    exact inf_le_right
  have hrN : (NB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
    rw [hNext,hm]
    exact inf_le_left
  have hrO : (OB x u).mulVecLin.range ≤ (MB x u).mulVecLin.range := by
    rw [hOut,hm]
    exact inf_le_left
  have hd : finrank ℂ (MB x u).mulVecLin.range = Fintype.card (F u) := by
    rw [hm,hU,hc]
  have ht : (MB x u).mulVecLin.range ⊔ (Pout u).ker = ⊤ := by
    rw [hm,hp]
    exact ho u
  have hA : Fintype.card (D u⊕OC u) = Fintype.card (F u) + finrank ℂ (Pout u).ker - Fintype.card (Fin b) := by
    rw [hc,hp,hU,Fintype.card_fin]
    exact ha u
  let v := fun j => t (.inr ⟨u,j⟩)
  exact x2_mixed_owner_out_kernel0450 v (star u) (e u) (NB x u) (OB x u) (MB x u)
    (Pout u) hOB (hs u) hd ht hA (hy u)
    (x2_mixed_owner_frame_range0338 v (star u) (e u) (NB x u) (OB x u) (MB x u) hrN hrO)

#print axioms x2_mixed_chart_out_kernel0450
end RectangularH3.X2
