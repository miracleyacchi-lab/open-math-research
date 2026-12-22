import X2CotypeTargetIntersection1949
import X2CotypeActualBanks1949
import X2CotypeOwnerRankTarget1949
import X2CotypeNativeGuard1444
import X2CotypePhysicalTargetPoint1419
import X2CotypeCommonPhysical1352

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.Contact

variable {G J₀ : Type} {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

/-- An actual full Y bank for each owner on the very same shared raw
variable ring as the seed.  Separate assignments are allowed here:
the determinant products are formed only after these witnesses. -/
theorem x2_cotype_actual_y_witnesses1949 [Fintype G]
    (next out : G → G) (star : ∀u,Q u ⊕ T u)
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u)
    (ha : ∀u,Fintype.card (A u) = m u + m (next u) - b)
    (ho : ∀u,Fintype.card (D u ⊕ OC u) = m u + m (out u) - b)
    (hm : ∀u,m u ≤ b)
    (hPair : ∀u v : G,u ≠ v → b ≤ m u + m v)
    (hn : ∀u,u ≠ next u) (hout : ∀u,u ≠ out u) (hno : ∀u,next u ≠ out u)
    (hTriple : ∀u,m u + m (next u) + m (out u) ≤ 2*b)
    (q₀ : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let Own := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let NB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (next u))).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (cotypeUniversalIntersection1352 (Own u) (Own (out u))).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (Own u).map (eval x)
    let Rec := fun t => decodeNative0203 (x2CotypeNativeChart1444 (J₀:=J₀) (WC:=C) star e NB OB MB t)
    (∀u,(cotypeOwnerSource1444 (fun j => q₀ (.inr ⟨u,j⟩)) (star u) (e u)).det ≠ 0) →
    ∀u, ∃ t, Function.Injective (nativeFullY0203 ((Rec t).donor u)) := by
  classical
  intro Own NB OB MB Rec hS u
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,hI,hTop,hDis⟩ :=
    (x2_cotype_common_physical1352 (K:=ℂ) next out hm hPair hn hout hno hTriple).nonempty
  let U (j : G) := (cotypeOwnerEval1352 x j).mulVecLin.range
  have hup : U u ⊔ U (next u) = ⊤ := hTop u (next u) (hn u)
  have huo : U u ⊔ U (out u) = ⊤ := hTop u (out u) (hout u)
  obtain ⟨hM,hU,hNB,hOB,_⟩ := x2_cotype_actual_banks1949 x u (next u) (out u) hI hup huo
  have hA : Fintype.card (A u) = finrank ℂ (U u) + finrank ℂ (U (next u)) - finrank ℂ (Fin b → ℂ) := by
    rw [hU,hU,Module.finrank_fin_fun]
    exact ha u
  have hO : Fintype.card (D u ⊕ OC u) = finrank ℂ (U u) + finrank ℂ (U (out u)) - finrank ℂ (Fin b → ℂ) := by
    rw [hU,hU,Module.finrank_fin_fun]
    exact ho u
  have hE : finrank ℂ (U u) = Fintype.card (A u) + Fintype.card (D u ⊕ OC u) + Fintype.card (EC u) := by
    rw [hU,← hc u,Fintype.card_congr (e u)]
    simp only [Fintype.card_sum]
    omega
  obtain ⟨c,hc',hcn,hco,hce⟩ :=
    x2_cotype_target_intersection1949 (U u) (U (next u)) (U (out u)) (hDis u) hup huo hA hO hE
  let s := fun j => q₀ (.inr ⟨u,j⟩)
  obtain ⟨X,Y,Z,hf⟩ := x2_cotype_owner_rank_target1949 s (star u) (e u) (NB x u) (OB x u) (MB x u)
    (hS u) c hc' (by rw [hNB]; exact hcn) (by rw [hOB]; exact hco) (by rw [hM]; exact hce)
  let s' := x2SetCotypeOwnerTarget1444 s X Y Z
  let Slots (v : G) := CotypeOwnerSlot1444 (B v) (Q v ⊕ T v) J₀
    (A v) (D v) (OC v) (EC v) (C v) UType[v,next v] UType[v,out v] (Fin (m v))
  let t : Ω ⊕ (Σv,Slots v) → ℂ :=
    Sum.elim x (fun j => Function.update (fun v l => q₀ (.inr ⟨v,l⟩)) u s' j.1 j.2)
  have ht : t ∘ Sum.inl = x := rfl
  have hs : (fun j => t (.inr ⟨u,j⟩)) = s' := by
    funext j
    change Function.update (fun v l => q₀ (.inr ⟨v,l⟩)) u s' u j = _
    rw [Function.update_self]
  refine ⟨t,?_⟩
  change Function.Injective (cotypeOwnerFrame1444
    (fun j => t (.inr ⟨u,j⟩)) (star u) (e u) (NB (t ∘ Sum.inl) u) (OB (t ∘ Sum.inl) u)
      (MB (t ∘ Sum.inl) u)).mulVec
  rwa [hs,ht]

#print axioms x2_cotype_actual_y_witnesses1949
end RectangularH3.X2
