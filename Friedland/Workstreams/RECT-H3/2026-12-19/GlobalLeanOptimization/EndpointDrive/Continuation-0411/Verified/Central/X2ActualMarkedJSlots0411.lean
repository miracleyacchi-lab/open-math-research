import X2AnchoredMarkedISlots0143
import X2MarkedWaveSpan0338
namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Submodule Module
open scoped BigOperators
variable {K B Q T OC EC N I J₀ Ω V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype OC] [Fintype EC]
  [Fintype I] [Fintype N] [DecidableEq N] [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
local notation "F" => B ⊕ (Q ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))

/-- Same physical Jj, marked incoming and outgoing banks; literal .wp/.wc
   slots read the two subbanks rather than treating WC as zero. -/
theorem x2_actual_marked_j_slots0411
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K)) (x : Ω → K)
    (Jj : (F→K) →ₗ[K] (N→K)) (P : (N→K) →ₗ[K] (I→K))
    (Ui : Submodule K (N→K))
    (d r : ℕ) (hr : r≤d) (w : (Fin (d-r)⊕Fin r)→B→K)
    (hw : LinearIndependent K w) (s ds : F→K) (z : F→J₀→K)
    (hs : Function.Injective s) (anchor : K) (star : T)
    (e : F ≃ (Fin (d-r)⊕Fin r) ⊕ (Fin (d-r)⊕OC) ⊕ EC)
    (hSize : Fintype.card (Fin (d-r))+Fintype.card OC + Fintype.card I = Fintype.card F)
    (hY : Function.Surjective (P.comp Jj))
    (hN : Jj.range⊔Ui=⊤) (hO : Jj.range⊔P.ker=⊤)
    (hRO : (Own.map (eval x)).mulVecLin.range=Jj.range)
    (hRN : (Next.map (eval x)).mulVecLin.range=Ui)
    (hRX : (Out.map (eval x)).mulVecLin.range=P.ker) :
    let R : LiteralDonor0134 K B (Q⊕T) N J₀ := ⟨s,ds,Jj ∘ Pi.basisFun K F,z⟩
    let lift := nativeBasicLift0203 (K:=K) (B:=B) (E:=Q⊕T)
    let W := span K (Set.range (lift ∘ w))
    let O := (P.comp Jj).ker
    let S := span K (Set.range ((ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l))
      (s (.inr (.inr star))) ∘ w) ∘ (Sum.inl : Fin (d-r)→Fin (d-r)⊕Fin r)))
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    (Ui.mkQ.comp Jj).ker=W → (P.ker.mkQ.comp Jj).ker=O → Disjoint O W → S≤O →
    ∃ v : CotypeOwnerSlot1444 B (Q⊕T) J₀ (Fin (d-r)⊕Fin r) (Fin (d-r)) OC EC (Fin r) CN CO V₃ → K,
      (∀ l j,cotypeOwnerFrame1444 v (.inr star) e NB OB (Own.map (eval x)) j l = R.y l j) ∧
      (∀ l,v (.slope l)=R.slope l) ∧ (∀ l,v (.speed l)=R.speed l) ∧
      (∀ l j,v (.third l j)=R.z l j) ∧ (∀ l b,v (.w b l)=w l b) ∧
      (∀ l b,∑ k : Fin (d-r)⊕Fin r, v (.w b k) * v (.wp k l) = w (.inl l) b) ∧
      (∀ l b,∑ k : Fin (d-r)⊕Fin r, v (.w b k) * v (.wc k l) = w (.inr l) b) ∧ v .anchor=anchor := by
  intro R lift W O S NB OB hWk hOk hDis hS
  have hL : Function.Injective lift := fun f g h => funext (fun l=>congrFun h (.inl l))
  have hWL : LinearIndependent K (lift ∘ w) := hw.map' lift (LinearMap.ker_eq_bot.mpr hL)
  have hDimW : finrank K W=d := by
    rw [finrank_span_eq_card hWL]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr]
  have hDim : Fintype.card (Fin (d-r)) + Fintype.card OC = finrank K O := by
    have h := (P.comp Jj).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hY,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    change Fintype.card I + finrank K O = Fintype.card F at h
    omega
  let Jmat : Matrix N F K := fun i j=>R.y j i
  have hM : Jmat=LinearMap.toMatrix' Jj := by
    ext i j
    simp [Jmat,R,LinearMap.toMatrix'_apply,Pi.basisFun_apply]
  have hJM : Jmat.mulVecLin=Jj := by rw [hM]; exact Matrix.toLin'_toMatrix' Jj
  have hEq := marked_wave_span_eq0338 s (s (.inr (.inr star))) (w ∘ Sum.inl : Fin (d-r)→B→K)
  have hSM : (span K (Set.range (lift ∘ (fun l : Fin (d-r)=>w (.inl l))))).map
      (coordinateDiagonal (slopeDiagonal0113 s (s (.inr (.inr star)))))≤O := by
    change S≤O at hS
    dsimp [S] at hS
    rw [Function.comp_assoc,hEq] at hS
    exact hS
  exact x2_anchored_marked_i_slots0143 Own Next Out x R d r hr w hs anchor (.inr star) e O hDim
    hDimW hSM hDis
    (by rw [hRO,hRN]; exact hN)
    (by rw [hRO,hRX]; exact hO)
    (by change Jmat.mulVecLin.range≤_; rw [hJM,hRO])
    (by change (((Next.map (eval x)).mulVecLin.range).mkQ.comp Jmat.mulVecLin).ker=W; rw [hRN,hJM]; exact hWk)
    (by change (((Out.map (eval x)).mulVecLin.range).mkQ.comp Jmat.mulVecLin).ker=O; rw [hRX,hJM]; exact hOk)

#print axioms x2_actual_marked_j_slots0411
end RectangularH3.X2
