import X2CotypeNativePivotSourceOpen1949
import X2CotypeNativeYOpen1949
import X2CotypeActualYWitnesses1949
import X2CotypeChartPhysicalKernel1949
import X2CotypeCommonPhysical1352

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact

variable {G J₀ J : Type} [Fintype G] [Fintype J₀]
variable {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))
local notation "Raw[" n "," o "]" => (Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,n u] UType[u,o u] (Fin (m u))))

/-- Principal open forcing the exact native guard on the original cotype
raw chart, including the next-owner kernel. The seed is used only for
native minors, and all ambient cotype rank conditions are supplied by
the existing same-parameter ambient polynomial. -/
theorem x2_cotype_generic_from_det_pivot2033
    (next out : G → G) (star : ∀u,Q u ⊕ T u)
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u)
    (ha : ∀u,Fintype.card (A u) = m u + m (next u) - b)
    (hOut : ∀u,Fintype.card (D u ⊕ OC u) = m u + m (out u) - b)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (ho : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (g p : G) (SY : YTopSplit0203 ℂ B Q T g (Fin b) (Fin (b-m g)))
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J) (q₀ : Raw[next,out] → ℂ) :
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let Nxt := fun u => cotypeUniversalIntersection1352 (Own u) (Own (next u))
    let Out := fun u => cotypeUniversalIntersection1352 (Own u) (Own (out u))
    let NB := fun (x : Ω → ℂ) u => (Nxt u).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (Out u).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (Own u).map (eval x)
    let Pnext := fun (x : Ω → ℂ) u => cotypeNeighborQuot1702 x (next u)
    (∀ u,(cotypeOwnerSource1444 (fun j => q₀ (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) →
    NativePivotGuard0203 (decodeNative0203
      (x2CotypeNativeChart1444 (WC:=C) star e NB OB MB q₀)) g p SY SZ →
    Generic (cotypeNativeGuard1444 (WC:=C) star e NB OB MB g p SY SZ Pnext) := by
  intro Own Nxt Out NB OB MB Pnext hs hp
  have hY := x2_cotype_actual_y_witnesses1949 next out star e hc ha hOut hm hPair hn ho hno hTriple q₀ hs
  have hNY := x2_cotype_native_y_open1949 star e Nxt Out Own hY
  have hND := x2_cotype_native_pivot_source_open1949 star e Nxt Out Own g p SY SZ q₀ hp hs
  let U (x : Ω → ℂ) (u : G) := (cotypeOwnerEval1352 x u).mulVecLin.range
  let H (x : Ω → ℂ) :=
    (∀ u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) ∧
    (∀ u,U x u ⊔ U x (next u) = ⊤) ∧
    (∀ u,U x u ⊔ U x (out u) = ⊤)
  have hC : Generic H := (x2_cotype_common_physical1352 next out hm hPair hn ho hno hTriple).mono
    (fun _ h => ⟨h.1,fun u => h.2.1 u (next u) (hn u),fun u => h.2.1 u (out u) (ho u)⟩)
  have hLift : Generic (fun t : Raw[next,out] → ℂ => H (t ∘ Sum.inl)) := by
    obtain ⟨f,hf,hfH⟩ := hC
    refine ⟨rename Sum.inl f,?_ ,fun t ht => hfH (t ∘ Sum.inl) ?_⟩
    · intro hz
      apply hf
      apply (rename_injective Sum.inl Sum.inl_injective (R:=ℂ))
      rwa [map_zero]
    · rwa [MvPolynomial.eval_rename] at ht
  apply ((hND.and hNY).and hLift).mono
  rintro t ⟨⟨⟨hp',hs'⟩,hY'⟩,⟨hI,hN,hO⟩⟩
  refine ⟨?_,hs',hp',?_⟩
  · intro u b he
    have h : (Sum.inl b : F u) = .inr (star u) := hp'.slopeDistinct u he
    exact Sum.inl_ne_inr h
  · exact x2_cotype_chart_physical_kernel1949 next out star e hc ha t hI hN hO hs' hY'

#print axioms x2_cotype_generic_from_det_pivot2033
end RectangularH3.X2
