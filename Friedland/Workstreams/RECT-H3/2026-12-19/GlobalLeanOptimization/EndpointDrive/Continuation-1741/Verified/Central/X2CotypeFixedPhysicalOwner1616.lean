import X2CotypeFixedSourceSlots1702
import X2CotypeOwnerRawAdmission1444

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {K σ N B T J A D H V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype N] [DecidableEq N] [Fintype A] [Fintype D]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => (B ⊕ T)
local notation "CNext" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "COut" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))

/-- Real original chart seed for one physical owner, including every source
and target coefficient. The selected first/third data do not change. -/
theorem x2_cotype_fixed_physical_owner1616
    (Own : Matrix N V₃ (MvPolynomial σ K))
    (Next : Matrix N V₁ (MvPolynomial σ K))
    (Out : Matrix N V₂ (MvPolynomial σ K))
    (x : σ → K) (J₀ : Matrix N F K)
    (s d : F → K) (z : F → J → K) (anchor : K) (star : T)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
    (W O : Submodule K (F → K))
    (hs : ∀ i : B,s (.inl i) ≠ s (.inr star))
    (hW : ∀ i,(cotypeBasicLift1444 (T:=T) WB).col i ∈ W)
    (hO : ∀ i, markedPhysicalDiagonal1352 s (s (.inr star))
      ((cotypeBasicLift1444 (T:=T) WB * WP).col i) ∈ O)
    (hw : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col)
    (hwp : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB * WP).col)
    (hDis : Disjoint W O)
    {U E : Type} [Fintype U] [Fintype E]
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (hOut : Fintype.card D + Fintype.card U = Module.finrank K O) :
    let U₀ := LinearMap.range (Own.map (eval x)).mulVecLin
    let UN := LinearMap.range (Next.map (eval x)).mulVecLin
    let UO := LinearMap.range (Out.map (eval x)).mulVecLin
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    U₀ ⊔ UN = ⊤ → U₀ ⊔ UO = ⊤ → LinearMap.range J₀.mulVecLin ≤ U₀ →
    (UN.mkQ.comp J₀.mulVecLin).ker = W →
    (UO.mkQ.comp J₀.mulVecLin).ker = O →
    ∃ (t : CotypeOwnerSlot1444 B T J A D U E H CNext COut V₃ → K),
      (cotypeOwnerSource1444 t star e).det ≠ 0 ∧
      cotypeOwnerFrame1444 t star e NB OB (Own.map (eval x)) = J₀ ∧
      (∀ i,t (.slope i)=s i) ∧ (∀ i,t (.speed i)=d i) ∧ (∀ i j,t (.third i j)=z i j) ∧
      (∀ i j,t (.w i j)=WB i j) ∧ (∀ i j,t (.wp i j)=WP i j) ∧
      (∀ i j,t (.wc i j)=WC i j) ∧ t .anchor = anchor := by
  intro U₀ UN UO NB OB hpN hpO hR hKW hKO
  obtain ⟨t₀,hS,hHead,hTail,hsl,hsp,hz,hw',hwp',hwc',ha⟩ :=
    x2_cotype_fixed_source_slots1702 (VN:=CNext) (VO:=COut) (VV:=V₃)
      s d z anchor star WB WP WC W O hs hW hO hw hwp hDis e hOut
  obtain ⟨X,Y,Z,hSrc,hJ⟩ :=
    x2_cotype_owner_raw_admission1444 t₀ star e Own Next Out x J₀ W O
      hS hpN hpO hR hKW hKO hHead hTail
  refine ⟨x2SetCotypeOwnerTarget1444 t₀ X Y Z, ?_,hJ,
    hsl,hsp,hz,hw',hwp',hwc',ha⟩
  rw [hSrc]
  exact hS

#print axioms x2_cotype_fixed_physical_owner1616
end RectangularH3.X2
