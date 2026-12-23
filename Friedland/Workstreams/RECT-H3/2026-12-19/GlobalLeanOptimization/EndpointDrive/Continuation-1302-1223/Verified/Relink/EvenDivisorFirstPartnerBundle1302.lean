import EvenDivisorMarkedKernel1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- Actual V24 §6.157 full-partner witness: the arithmetic cost
q*(k-2)≤D supplies every original mark allocation; the same Y/t/ker
frame works for every label i and all q receivers simultaneously.
Only the later realization of these free quotient matrices by the
receiver pair-kernels and the final partial receiver remain. -/
theorem exists_first_partner_bundle1302 (k D q : ℕ)
    (hk : 3≤k) (hD : 0<D) (hcost : q*(k-2)≤D) :
    ∃ (α : Fin q × Fin (k-2) ↪ Fin D)
      (t : Fin (k+2*D)→ℂ)
      (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
      (w : Fin D→Fin (k+2*D)→ℂ),
      Function.Injective t ∧ Function.Surjective Y.mulVec ∧
      (∀ i, Y ⟨0,by omega⟩ i=1) ∧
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
         (∀ g j,c (α (g,j))=0)) := by
  classical
  obtain ⟨α⟩ : Nonempty (Fin q × Fin (k-2) ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcost)
  obtain ⟨t,Y,w,ht,hY,h0,hw,hd⟩:=exists_marked_moment_frame1302 k D (by omega) hD
  refine ⟨α,t,Y,w,ht,hY,h0,hw,hd,marked_kernel_exact1302 t Y w hY hw hd,?_,?_⟩
  · intro i target
    exact first_partner_actual_surj1302 (by omega) α t Y w h0 hw hd i target
  · intro c
    exact marked_kernel_selected_vanish_iff1302 α t Y w hd c
#print axioms exists_first_partner_bundle1302
end RectangularH3.EvenDivisor
