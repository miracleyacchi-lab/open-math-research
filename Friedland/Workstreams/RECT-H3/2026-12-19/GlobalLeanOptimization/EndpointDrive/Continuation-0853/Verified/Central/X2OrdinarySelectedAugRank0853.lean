import X2MixedSameRawRank0411
import X2MixedSelectedProjection0411
import X2SelectedBasicRoster0411
import X2OrdinaryFullFree0245

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule RectangularH3.X1
variable {G J₀ I J S : Type} [Fintype G] [DecidableEq G] [Fintype S] [DecidableEq S]
  [Fintype J₀] [Fintype I] [Fintype J]
variable {B Q T A D OC EC C : G → Type}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (A u)] [∀u,Fintype (D u)] [∀u,Fintype (C u)]
variable {b : ℕ} {m : G → ℕ}
local notation "F" => Site0203 B Q T
local notation "Ω" => CotypeCoord1352 G b m
local notation "UType[" u "," v "]" => ((Fin b ↪ (Fin (m u) ⊕ Fin (m v))) × (Fin (m u) ⊕ Fin (m v)))

omit [Fintype G] in
/-- The actual j-roster augmentation is full row rank when its selected
K-coordinate basic vectors project onto the receiver. This is the
starless j entrance to maximal basic Hall, not the marked-j exceptional
budget estimate: the literal projected basis spans all free third
directions. No separate H0 rank witness is needed for this augmentation. -/
theorem x2_ordinary_selected_aug_rank0853
    (next out : G → G) (star : ∀u,Option (Q u ⊕ T u))
    (e : ∀u,F u ≃ A u ⊕ (D u ⊕ OC u) ⊕ EC u)
    (hc : ∀u,Fintype.card (F u) = m u) (g p i j : G)
    (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
    (SZ : ZTopSplit0203 ℂ B Q T g p J₀ J)
    (pick : S↪B j) (ρ : Fin b ≃ Fin (m g) ⊕ S)
    (roster : Finset (rawBasic0134 (B:=B)))
    (hPick : ∀l,(⟨j,pick l⟩ : rawBasic0134 (B:=B))∈roster)
    (t : Ω ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u ⊕ T u) J₀
      (A u) (D u) (OC u) (EC u) (C u) UType[u,next u] UType[u,out u] (Fin (m u))) → ℂ) :
    let x := t ∘ Sum.inl
    let O := fun u => cotypeOwnerRaw1352 (K:=ℂ) (m:=m) (b:=b) u
    let N := fun u => cotypeUniversalIntersection1352 (O u) (O (next u))
    let D' := fun u => cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB := fun (x : Ω → ℂ) u => (N u).map (eval x)
    let OB := fun (x : Ω → ℂ) u => (D' u).map (eval x)
    let MB := fun (x : Ω → ℂ) u => (O u).map (eval x)
    let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    let U := fun u => (cotypeOwnerEval1352 x u).mulVecLin.range
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=C) (J₀:=J₀) star e N D' O
    let Y : Matrix (Fin b) S (MvPolynomial _ ℂ) := fun i l => orig (.y j (.inl (pick l)) i)
    let Ug := (O g).map (rename Sum.inl)
    let jRoster:=roster.filter (fun h=>h.1=j)
    (∀u,Function.Injective (cotypeOwnerEval1352 x u).mulVec) →
    U g ⊔ U (next g) = ⊤ → U g ⊔ U (out g) = ⊤ →
    ∀ _hp : NativePivotGuard0203 Rec g p SY SZ,
    eval t (((Matrix.fromCols Ug Y).submatrix ρ.symm _root_.id).det) ≠ 0 →
    (((nativeProfileMatrix0245 g p i j SY SZ jRoster).map (bind₁ orig)).map (eval t)).rank =
      Fintype.card I*Fintype.card J := by
  classical
  intro x O N D' NB OB MB Rec U orig Y Ug jRoster hi hn ho hp hdet
  let R := normalizedPhysicalRow0203 Rec g p SY SZ hp
  have hT : Function.Surjective (Fintype.linearCombination ℂ (fun h : S =>
      (R.donor j).y (.inl (pick h)))) :=
    x2_mixed_selected_projection0411 next out star e hc g p j SY SZ pick ρ t hi hn ho hp hdet
  obtain ⟨s,hs,hOwn,hCard,hY⟩ := x2_selected_basic_roster0411 R j pick roster hPick hT
  have hs' : s⊆jRoster := fun l hl=>Finset.mem_filter.mpr ⟨hs hl,hOwn l hl⟩
  have hSat := literal_ordinary_profile_saturates0245 R i j s jRoster hs' hY
  let H := span ℂ (Set.range (R.core i j))
  have hDim := H.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hDim
  have hEval (s : Finset (rawBasic0134 (B:=B))) :
      (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)).rank =
        (normalizedFullFree0203 Rec g p i j SY SZ hp s).rank :=
    x2_mixed_same_raw_rank0411 star e N D' O t g p i j s SY SZ
      (actualNormalizedQuot0203 SY (nativeYMarked0203 Rec g) hp.yTop)
      (actual_normalized_quot_onto0203 _ _ _) (actual_normalized_quot_ker0203 _ _ _) hp
  have hProfile := literal_profile_quotient_read0245 R i j jRoster
  rw [hSat] at hProfile
  have hFull := augmented_freeThird_rank_readback0134 (R.core i j) R.freeBasicY jRoster
  rw [hEval jRoster]
  change (augmentedFreeThird0134 (R.core i j) R.freeBasicY jRoster).rank=_
  change (augmentedFreeThird0134 (R.core i j) R.freeBasicY jRoster).rank =
      finrank ℂ H+finrank ℂ ↑(jRoster.sup (fun l =>
        ((freeThirdColumn0134 (J:=J) (R.freeBasicY l)).range).map H.mkQ)) at hFull
  change finrank ℂ ((I×J→ℂ) ⧸ H)=finrank ℂ ↑(jRoster.sup (fun l =>
        ((freeThirdColumn0134 (J:=J) (R.freeBasicY l)).range).map H.mkQ)) at hProfile
  rw [hFull,←hProfile]
  omega

#print axioms x2_ordinary_selected_aug_rank0853
end RectangularH3.X2
