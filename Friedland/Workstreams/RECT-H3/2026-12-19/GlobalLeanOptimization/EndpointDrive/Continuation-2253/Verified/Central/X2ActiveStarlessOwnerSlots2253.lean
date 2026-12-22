import X2CotypeFixedStarlessOwner2253
import X2MixedNativeLocalWitness2253
import X2CotypeFixedMarkCoordinates1741

namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped BigOperators

variable {K B Q T A D C OC EC N J₀ Ω V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype A] [Fintype D] [IsEmpty D]
  [Fintype OC] [Fintype EC] [Fintype N] [DecidableEq N]
  [DecidableEq B] [DecidableEq Q] [DecidableEq T]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => B ⊕ (Q ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))

/-- Supply the exact active-owner slot input from the literal (77) source
and physical Next/Out pullbacks. Inactive owners do not enter this
construction; all selected marks and scalar columns are retained. -/
theorem x2_active_starless_owner_slots2253
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K))
    (x : Ω → K)
    (R : LiteralDonor0134 K B (Q ⊕ T) N J₀)
    (w : A → B → K) (wp : D → B → K) (wc : C → B → K) (anchor : K)
    (e : F ≃ A ⊕ (D ⊕ OC) ⊕ EC)
    (W O : Submodule K (F → K))
    (hOut : Fintype.card D + Fintype.card OC = Module.finrank K O)
    (hW : ∀ i, nativeBasicLift0203 (E:=Q ⊕ T) (w i) ∈ W)
    (hw : LinearIndependent K (fun i => nativeBasicLift0203 (E:=Q ⊕ T) (w i)))
    (hDis : Disjoint W O)
    (hWCmem : ∀ j,wc j ∈ Submodule.span K (Set.range w)) :
    let J₀mat : Matrix N F K := fun i j => R.y j i
    let U₀ := LinearMap.range (Own.map (eval x)).mulVecLin
    let UN := LinearMap.range (Next.map (eval x)).mulVecLin
    let UO := LinearMap.range (Out.map (eval x)).mulVecLin
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    U₀ ⊔ UN = ⊤ → U₀ ⊔ UO = ⊤ → LinearMap.range J₀mat.mulVecLin ≤ U₀ →
    (UN.mkQ.comp J₀mat.mulVecLin).ker = W →
    (UO.mkQ.comp J₀mat.mulVecLin).ker = O →
    ∃ v : CotypeOwnerSlot1444 B (Q ⊕ T) J₀ A D OC EC C CN CO V₃ → K,
      (∀ l j,cotypeMixedOwnerFrame2253 v none e NB OB (Own.map (eval x)) j l = R.y l j) ∧
      (∀ l,v (.slope l) = R.slope l) ∧ (∀ l,v (.speed l) = R.speed l) ∧
      (∀ l j,v (.third l j) = R.z l j) ∧
      (∀ l b,v (.w b l) = w l b) ∧
      (∀ l b,∑ k : A, v (.w b k) * v (.wp k l) = wp l b) ∧
      (∀ l b,∑ k : A, v (.w b k) * v (.wc k l) = wc l b) ∧ v .anchor = anchor := by
  intro J₀mat U₀ UN UO NB OB hn ho hR hNK hOK
  obtain ⟨W₁,W₂,_,hWC,_⟩ :=
    x2_cotype_fixed_mark_coordinates1741 (T:=Q ⊕ T) w wp wc
      (fun i => isEmptyElim i) hWCmem
  let WB : Matrix B A K := fun i j => w j i
  obtain ⟨t,_,hJ,hsl,hsp,hz,hwa,_,hca,ha⟩ :=
    x2_cotype_fixed_starless_owner2253 Own Next Out x J₀mat R.slope R.speed R.z anchor
      WB W₁ W₂ W O hW hw hDis e hOut hn ho hR hNK hOK
  refine ⟨t,fun l j => congrFun (congrFun hJ j) l,hsl,hsp,hz,fun l b => hwa b l,?_,?_,ha⟩
  · intro l; exact isEmptyElim l
  · intro l b
    rw [hWC]
    exact Finset.sum_congr rfl (fun k _ => by rw [hwa,hca])

#print axioms x2_active_starless_owner_slots2253
end RectangularH3.X2
