import X2ActiveStarlessOwnerSlots2253

namespace RectangularH3.X2
open Matrix MvPolynomial LinearMap Submodule Module
open scoped BigOperators

variable {K B Q T A C D OC EC N I J₀ Ω V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype A] [Fintype I]
  [Fintype OC] [Fintype EC] [Fintype D] [IsEmpty D] [Fintype N] [DecidableEq N]
  [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => B ⊕ (Q ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))

theorem x2_actual_emptyWP_j_slots0225
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K)) (x : Ω → K)
    (Jj : (F→K) →ₗ[K] (N→K)) (P : (N→K) →ₗ[K] (I→K))
    (Ui : Submodule K (N→K))
    (w : A→B→K) (hw : LinearIndependent K w) (s ds : F→K) (z : F→J₀→K)
    (anchor : K) (e : F ≃ A ⊕ (D ⊕ OC) ⊕ EC)
    (hSize : Fintype.card OC + Fintype.card I = Fintype.card F)
    (hY : Function.Surjective (P.comp Jj))
    (hN : Jj.range⊔Ui=⊤) (hO : Jj.range⊔P.ker=⊤)
    (hRO : (Own.map (eval x)).mulVecLin.range=Jj.range)
    (hRN : (Next.map (eval x)).mulVecLin.range=Ui)
    (hRX : (Out.map (eval x)).mulVecLin.range=P.ker) :
    let R : LiteralDonor0134 K B (Q⊕T) N J₀ := ⟨s,ds,Jj ∘ Pi.basisFun K F,z⟩
    let lift := nativeBasicLift0203 (K:=K) (B:=B) (E:=Q⊕T)
    let W := span K (Set.range (lift ∘ w))
    let O := (P.comp Jj).ker
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    (Ui.mkQ.comp Jj).ker=W → (P.ker.mkQ.comp Jj).ker=O → Disjoint O W →
    ∃ v : CotypeOwnerSlot1444 B (Q⊕T) J₀ A D OC EC C CN CO V₃ → K,
      (∀ l j,cotypeMixedOwnerFrame2253 v none e NB OB (Own.map (eval x)) j l = R.y l j) ∧
      (∀ l,v (.slope l)=R.slope l) ∧ (∀ l,v (.speed l)=R.speed l) ∧
      (∀ l j,v (.third l j)=R.z l j) ∧ (∀ l b,v (.w b l)=w l b) ∧
      (∀ l b,∑ k : A, v (.w b k) * v (.wp k l) = (isEmptyElim l : B→K) b) ∧
      (∀ (l : C) b,∑ k : A, v (.w b k) * v (.wc k l) = 0) ∧ v .anchor=anchor := by
  intro R lift W O NB OB hWk hOk hDis
  have hLift : Function.Injective lift := by
    intro f g h
    funext l
    exact congrFun h (.inl l)
  have hWL : LinearIndependent K (lift ∘ w) := hw.map' lift (LinearMap.ker_eq_bot.mpr hLift)
  have hDim : Fintype.card D + Fintype.card OC = finrank K O := by
    have h := (P.comp Jj).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hY,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h
    change Fintype.card I + finrank K O = Fintype.card F at h
    simp only [Fintype.card_eq_zero,zero_add]
    omega
  let Jmat : Matrix N F K := fun i j => R.y j i
  have hM : Jmat=LinearMap.toMatrix' Jj := by
    ext i j
    simp [Jmat,R,LinearMap.toMatrix'_apply,Pi.basisFun_apply]
  have hJM : Jmat.mulVecLin=Jj := by
    rw [hM]
    exact Matrix.toLin'_toMatrix' Jj
  exact x2_active_starless_owner_slots2253 Own Next Out x R w
    (fun i : D => isEmptyElim i) (fun _ : C => fun _ => 0) anchor e W O hDim
    (fun t=>subset_span ⟨t,rfl⟩) hWL hDis.symm (fun _=>zero_mem _)
    (by rw [hRO,hRN]; exact hN) (by rw [hRO,hRX]; exact hO)
    (by change Jmat.mulVecLin.range≤_; rw [hJM,hRO])
    (by change (((Next.map (eval x)).mulVecLin.range).mkQ.comp Jmat.mulVecLin).ker=W; rw [hRN,hJM]; exact hWk)
    (by change (((Out.map (eval x)).mulVecLin.range).mkQ.comp Jmat.mulVecLin).ker=O; rw [hRX,hJM]; exact hOk)

#print axioms x2_actual_emptyWP_j_slots0225
end RectangularH3.X2
