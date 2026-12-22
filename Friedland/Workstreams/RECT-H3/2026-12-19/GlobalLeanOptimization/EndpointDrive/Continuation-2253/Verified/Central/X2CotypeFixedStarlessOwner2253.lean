import X2CotypeStarlessSource2253
import X2CotypeLiteralSourceSlots1741
import X2CotypeOwnerRawAdmission1444

namespace RectangularH3.X2
open Matrix MvPolynomial

variable {K σ N B T J A D H V₁ V₂ V₃ : Type} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype N] [DecidableEq N] [Fintype A] [Fintype D] [IsEmpty D]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => (B ⊕ T)
local notation "CNext" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "COut" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))


variable {U E : Type}
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H CNext COut V₃

def cotypeStarlessOwnerSource2253
    (t : Slot → K) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) : Matrix F F K :=
  (cotypeFullOutSource1444 (cotypeBasicLift1444 (fun b j => t (.w b j)))
    (fun i j => t (.wp i j))
    (cotypeBasicCleared1419 (fun b => t (.slope (.inl b))) (t .anchor))
    (fun i j => t (.outRest i j)) (fun i j => t (.rest i j))).submatrix id e

noncomputable def cotypeStarlessOwnerFrame2253
    (t : Slot → K) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N CNext K) (Out : Matrix N COut K) (Own : Matrix N V₃ K) : Matrix N F K :=
  (cotypeTarget1419 Next Out Own (fun i j => t (.nxtCoef i j))
    (fun i j => t (.outCoef i j)) (fun i j => t (.ownCoef i j))).submatrix id e *
      (cotypeStarlessOwnerSource2253 t e).adjugate

/-- Admission of a true zero-remainder owner in the same original Next/Out/Own banks.
The absent star uses the existing anchor in an empty block, not a new site. -/
theorem x2_cotype_fixed_starless_owner2253
    (Own : Matrix N V₃ (MvPolynomial σ K))
    (Next : Matrix N V₁ (MvPolynomial σ K))
    (Out : Matrix N V₂ (MvPolynomial σ K))
    (x : σ → K) (J₀ : Matrix N F K)
    (s d : F → K) (z : F → J → K) (anchor : K)
    (WB : Matrix B A K) (WP : Matrix A D K) (WC : Matrix A H K)
    (W O : Submodule K (F → K))
    (hW : ∀ i,(cotypeBasicLift1444 (T:=T) WB).col i ∈ W)
    (hw : LinearIndependent K (cotypeBasicLift1444 (T:=T) WB).col)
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
      (cotypeStarlessOwnerSource2253 t e).det ≠ 0 ∧
      cotypeStarlessOwnerFrame2253 t e NB OB (Own.map (eval x)) = J₀ ∧
      (∀ i,t (.slope i)=s i) ∧ (∀ i,t (.speed i)=d i) ∧ (∀ i j,t (.third i j)=z i j) ∧
      (∀ i j,t (.w i j)=WB i j) ∧ (∀ i j,t (.wp i j)=WP i j) ∧
      (∀ i j,t (.wc i j)=WC i j) ∧ t .anchor = anchor := by
  intro U₀ UN UO NB OB hpN hpO hR hKW hKO
  obtain ⟨RO,RR,hS,hHead,hTail⟩ := x2_cotype_starless_source2253 WB WP
    (cotypeBasicCleared1419 (s ∘ Sum.inl) anchor) W O hw hW hDis e hOut
  let t₀ : CotypeOwnerSlot1444 B T J A D U E H CNext COut V₃ → K :=
    x2CotypeLiteralSourceSlots1741 s d z anchor WB WP WC RO RR
  let S := cotypeStarlessOwnerSource2253 t₀ e
  have hN : LinearMap.range NB.mulVecLin = U₀ ⊓ UN :=
    cotype_physical_target_point1419 Own Next x hpN
  have hB : LinearMap.range OB.mulVecLin = U₀ ⊓ UO :=
    cotype_physical_target_point1419 Own Out x hpO
  have own (j : F) : J₀.mulVec (S.col j) ∈ U₀ := hR ⟨S.col j,rfl⟩
  obtain ⟨X,hX,hread⟩ := x2_actual_bank_coefficient1419 S hS J₀ NB (e.symm ∘ Sum.inl)
    (fun i => by
      rw [hN]
      have hm : S.col (e.symm (Sum.inl i)) ∈ (UN.mkQ.comp J₀.mulVecLin).ker :=
        hKW.symm ▸ hHead i
      exact ⟨own _,(Submodule.Quotient.mk_eq_zero UN).mp hm⟩)
  obtain ⟨Y,hY,_⟩ := x2_actual_bank_coefficient1419 S hS J₀ OB
    (e.symm ∘ Sum.inr ∘ Sum.inl) (fun i => by
      rw [hB]
      have hm : S.col (e.symm (Sum.inr (Sum.inl i))) ∈ (UO.mkQ.comp J₀.mulVecLin).ker :=
        hKO.symm ▸ hTail i
      exact ⟨own _,(Submodule.Quotient.mk_eq_zero UO).mp hm⟩)
  obtain ⟨Z,hZ,_⟩ := x2_actual_bank_coefficient1419 S hS J₀ (Own.map (eval x))
    (e.symm ∘ Sum.inr ∘ Sum.inr) (fun i => own (e.symm (Sum.inr (Sum.inr i))))
  let t := x2SetCotypeOwnerTarget1444 t₀ X Y Z
  refine ⟨t,hS,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  change (cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z).submatrix id e * S.adjugate = J₀
  have hT : (cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z).submatrix id e =
        S.det⁻¹ • (J₀ * S) := by
    unfold cotypeTarget1419
    rw [hX,hY,hZ]
    ext i j
    rcases he : e j with (v|((v|v)|v))
    all_goals
      have hE := (congrArg e.symm he).symm.trans (e.symm_apply_apply j)
      simp only [Matrix.submatrix_apply,id_eq,he,Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr,Function.comp_apply,hE]
  rw [hT,hread]

#print axioms x2_cotype_fixed_starless_owner2253
end RectangularH3.X2
