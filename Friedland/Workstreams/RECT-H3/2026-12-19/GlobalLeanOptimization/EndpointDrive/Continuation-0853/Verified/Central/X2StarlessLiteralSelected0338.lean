import X2StarlessSelectedBanks0338
import X2NativeKernelFrame0203
namespace RectangularH3.X2
open LinearMap Module Submodule Matrix
variable {K B T A S : Type*} [Field K] [Infinite K]
  [Fintype B] [Fintype T] [Fintype A] [Fintype S]
local notation "F" => (B⊕T)

theorem x2_starless_literal_selected0338 {b : ℕ}
    (Ui : Submodule K (Fin b→K)) (P : (Fin b→K)→ₗ[K](S→K))
    (w : A→B→K) (hw : LinearIndependent K w) (pick : S↪B)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : Fintype.card F+finrank K Ui=b+Fintype.card A)
    (hK : Fintype.card S≤Fintype.card F) (hW : Fintype.card A≤Fintype.card S) :
    let lift := nativeBasicLift0203 (K:=K) (B:=B) (E:=T)
    let W := Submodule.span K (Set.range (lift ∘ w))
    ∃ J : (F→K)→ₗ[K](Fin b→K), Function.Injective J ∧
      Function.Surjective (P.comp J) ∧
      (Ui.mkQ.comp J).ker=W ∧ Disjoint (P.comp J).ker W ∧
      J.range⊔Ui=⊤ ∧ J.range⊔P.ker=⊤ ∧
      (P.ker.mkQ.comp J).ker=(P.comp J).ker ∧
      Function.Surjective (P.comp (Matrix.of (fun i l=>J (Pi.basisFun K F (.inl (pick l))) i)).mulVecLin) := by
  classical
  intro lift W
  have hLift : Function.Injective lift := by
    intro f g h
    funext i
    exact congrFun h (.inl i)
  have hWL : LinearIndependent K (lift ∘ w) := hw.map' lift (LinearMap.ker_eq_bot.mpr hLift)
  have hdW : finrank K W=Fintype.card A := finrank_span_eq_card hWL
  let sel : S→F→K := fun l=>Pi.basisFun K F (.inl (pick l))
  have hsel : LinearIndependent K sel :=
    (Pi.basisFun K F).linearIndependent.comp (Sum.inl ∘ pick)
      (Sum.inl_injective.comp pick.injective)
  let BK := Submodule.span K (Set.range sel)
  have hBK : finrank K BK=Fintype.card S := finrank_span_eq_card hsel
  have hDim' : finrank K ((F→K) ⧸ W)=finrank K ((Fin b→K) ⧸ Ui) := by
    have h₁:=W.finrank_quotient_add_finrank
    have h₂:=Ui.finrank_quotient_add_finrank
    rw [hdW,Module.finrank_fintype_fun_eq_card] at h₁
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h₂
    omega
  obtain ⟨J,hJI,hPJ,hNW,hOW,hSel,hN,hO,hQ⟩ :=
    x2_starless_selected_banks0338 Ui P W BK hP hDim'
      (by simp only [Module.finrank_fintype_fun_eq_card]; exact hK)
      (by rw [hdW,Module.finrank_fintype_fun_eq_card]; exact hW)
      (by rw [hBK,Module.finrank_fintype_fun_eq_card])
  refine ⟨J,hJI,hPJ,hNW,hOW,hN,hO,hQ,?_⟩
  let Y : Matrix (Fin b) S K := fun i l=>J (sel l) i
  have hY : Y.mulVecLin=J.comp (Fintype.linearCombination K sel) := by
    apply LinearMap.ext
    intro c
    change Y.mulVecLin c=J (Fintype.linearCombination K sel c)
    rw [Fintype.linearCombination_apply]
    have hLin : Y.mulVecLin c = ∑ l,c l • J (sel l) := by
      funext i
      change (∑ l, J (sel l) i * c l) = (∑ l,c l • J (sel l)) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [hLin,map_sum]
    simp only [map_smul]
  intro z
  obtain ⟨v,hv⟩ := hSel z
  have hvMem : (v:F→K)∈(Fintype.linearCombination K sel).range := by
    rw [Fintype.range_linearCombination]
    exact v.property
  obtain ⟨c,hc⟩ := hvMem
  refine ⟨c,?_⟩
  change P (Y.mulVecLin c)=z
  rw [hY,LinearMap.comp_apply,hc]
  exact hv
#print axioms x2_starless_literal_selected0338
end RectangularH3.X2
