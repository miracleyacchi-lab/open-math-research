import X2ActivePhysicalOwnerSlots2113
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Submodule Module
open scoped BigOperators

variable {K B Q T OC EC N J₀ Ω V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype OC] [Fintype EC]
  [Fintype N] [DecidableEq N] [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => B ⊕ (Q ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))

/-- Read the actual anchored primary frame from the same original ambient banks. -/
theorem x2_anchored_marked_i_slots0143
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K)) (x : Ω → K)
    (R : LiteralDonor0134 K B (Q ⊕ T) N J₀)
    (d r : ℕ) (hr : r≤d) (w : (Fin (d-r) ⊕ Fin r) → B → K)
    (hs : Function.Injective R.slope)
    (anchor : K) (star : Q ⊕ T)
    (e : F ≃ (Fin (d-r) ⊕ Fin r) ⊕ (Fin (d-r) ⊕ OC) ⊕ EC)
    (O : Submodule K (F→K)) (hOut : Fintype.card (Fin (d-r)) + Fintype.card OC = Module.finrank K O) :
    let wp := fun t : Fin (d-r) => w (.inl t)
    let wc := fun t : Fin r => w (.inr t)
    let lift := nativeBasicLift0203 (K:=K) (B:=B) (E:=Q⊕T)
    let W := span K (Set.range (lift ∘ w))
    let WP := span K (Set.range (lift ∘ wp))
    let S := WP.map (coordinateDiagonal (slopeDiagonal0113 R.slope (R.slope (.inr star))))
    let U₀ := LinearMap.range (Own.map (eval x)).mulVecLin
    let UN := LinearMap.range (Next.map (eval x)).mulVecLin
    let UO := LinearMap.range (Out.map (eval x)).mulVecLin
    let Jmat : Matrix N F K := fun i j => R.y j i
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    finrank K W=d → S≤O → Disjoint O W →
    U₀⊔UN=⊤ → U₀⊔UO=⊤ → Jmat.mulVecLin.range≤U₀ →
    (UN.mkQ.comp Jmat.mulVecLin).ker=W → (UO.mkQ.comp Jmat.mulVecLin).ker=O →
    ∃ v : CotypeOwnerSlot1444 B (Q⊕T) J₀ (Fin (d-r)⊕Fin r) (Fin (d-r)) OC EC (Fin r) CN CO V₃ → K,
      (∀ l j,cotypeOwnerFrame1444 v star e NB OB (Own.map (eval x)) j l = R.y l j) ∧
      (∀ l,v (.slope l)=R.slope l) ∧ (∀ l,v (.speed l)=R.speed l) ∧
      (∀ l j,v (.third l j)=R.z l j) ∧ (∀ l b,v (.w b l)=w l b) ∧
      (∀ l b,∑ k : Fin (d-r)⊕Fin r, v (.w b k) * v (.wp k l) = wp l b) ∧
      (∀ l b,∑ k : Fin (d-r)⊕Fin r, v (.w b k) * v (.wc k l) = wc l b) ∧ v .anchor=anchor := by
  intro wp wc lift W WP S U₀ UN UO Jmat NB OB hDim hSO hOW hN hO hJ hWk hOk
  have hSep (l : B) : R.slope (.inl l) ≠ R.slope (.inr star) := fun h => Sum.inl_ne_inr (hs h)
  have hI : LinearIndependent K (lift ∘ w) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin (d-r) ⊕ Fin r) = finrank K W
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr] using hDim.symm
  have hI' : LinearIndependent K (lift ∘ wp) := hI.comp Sum.inl Sum.inl_injective
  have hMark (t : Fin (d-r)) : markedPhysicalDiagonal1352 R.slope (R.slope (.inr star)) (lift (wp t)) ∈ O := by
    rw [(marked_physical_diagonal_read1352 R.slope (R.slope (.inr star)) hSep).2 _ (fun _ => rfl)]
    exact hSO (Submodule.mem_map_of_mem (subset_span ⟨t,rfl⟩))
  exact x2_active_physical_owner_slots2113 Own Next Out x R w wp wc anchor star e W O hOut hSep
    (fun t => subset_span ⟨t,rfl⟩) hMark hI hI' hOW.symm
    (fun t => subset_span ⟨.inl t,rfl⟩) (fun t => subset_span ⟨.inr t,rfl⟩) hN hO hJ hWk hOk

#print axioms x2_anchored_marked_i_slots0143
end RectangularH3.X2
