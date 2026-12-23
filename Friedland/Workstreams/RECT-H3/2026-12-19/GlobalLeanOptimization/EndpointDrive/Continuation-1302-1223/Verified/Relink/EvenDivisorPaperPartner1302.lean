import EvenDivisorPaperIntervalFrame1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators
/-- Consume the interval/mark readback and the earlier full partners on the
same prescribed original evaluation labels. The remaining marks are exactly
the coordinates of the kernel not consumed by the first q partners. -/
theorem paper_interval_partner_bundle1302 (k D q : ℕ)
    (hk:3≤k) (hD:0<D) (hcost:q*(k-2)≤D)
    (row : Fin (k+D) ↪ Fin (k+2*D))
    (mark : Fin D ↪ Fin (k+2*D))
    (hzero : (row ⟨0,by omega⟩).val=0)
    (hdis : ∀ i j,row i≠mark j)
    (hpred : ∀ j,(row (predecessor1302 k D j)).val+1=(mark j).val)
    (t : Fin (k+2*D)→ℂ) (ht : Function.Injective t) :
    ∃ (α : Fin q × Fin (k-2) ↪ Fin D)
      (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
      (w : Fin D→Fin (k+2*D)→ℂ),
      Function.Surjective Y.mulVec ∧
      (∀ i,Y ⟨0,by omega⟩ i=1) ∧
      (∀ j,Y.mulVec (w j)=0) ∧
      (∀ j,Y.mulVec (fun i=>t i*w j i)=
          fun i=>if i=predecessor1302 k D j then 1 else 0) ∧
      (let W : Matrix (Fin (k+2*D)) (Fin D) ℂ := fun i j=>w j i
       Function.Injective W.mulVec ∧ LinearMap.range W.mulVecLin=LinearMap.ker Y.mulVecLin) ∧
      (∀ i : Fin (k+2*D), ∀ target : Fin q→(Fin (k-2) ⊕ Fin 2)→ℂ,
        ∃ v : Fin (k+2*D)→ℂ, ∃ c1 c2 : Fin q→ℂ,
        Y.mulVec v=0 ∧ ∀ g j,
        firstPartnerP1_1302 (by omega) α g (Y.mulVec (fun l=>t l*v l)) j +
        c1 g*firstPartnerP1_1302 (by omega) α g (fun l=>Y l i) j +
        c2 g*firstPartnerP2_1302 (s:=k-2) (by omega) (fun l=>Y l i) j=target g j) ∧
      (∀ c : Fin D→ℂ,
        (∀ g j,Y.mulVec (fun i=>t i*(∑ l,c l*w l i))
          (predecessor1302 k D (α (g,j)))=0) ↔
         (∀ g j,c (α (g,j))=0)) ∧
      (∀ j s u i,u-1≤(mark j).val →
        (∑ l,(∑ h ∈ Finset.range u,t i^(u-1-h)*t l^h)*
          Y s l*w j l) =
          if (row s).val≤(mark j).val ∧ (mark j).val-(row s).val<u
          then t i^(u-1-((mark j).val-(row s).val)) else 0) := by
  classical
  obtain ⟨α⟩ : Nonempty (Fin q × Fin (k-2) ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcost)
  obtain ⟨Y,w,hY,h0,hw,hd,hpartial⟩:=
    paper_interval_common_frame1302 k D (by omega) hD row mark hzero hdis hpred t ht
  refine ⟨α,Y,w,hY,h0,hw,hd,marked_kernel_exact1302 t Y w hY hw hd,?_,?_,hpartial⟩
  · intro i target
    exact first_partner_actual_surj1302 (by omega) α t Y w h0 hw hd i target
  · intro c
    exact marked_kernel_selected_vanish_iff1302 α t Y w hd c
#print axioms paper_interval_partner_bundle1302
end RectangularH3.EvenDivisor
