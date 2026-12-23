import FourDesiredRankSchedule1405
import FourOneSideRank1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

theorem paper_one_side_from_schedule1405 {l q v k b D:ℕ}
    (hD:0<D) (hb:k+D-1≤b) (hm:q*l+v=b+D)
    (hSchedule : ∃ (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
      (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      ((∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (ordinaryIdx1405 0) ∧ 2≤W (ordinaryIdx1405 1))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0) :
    ∃ e:ℕ, ∃ W:Fin D→ℕ,
      e+(∑j,W j)=b ∧
      ∃ (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∃ (Y:Matrix (PaperRows1405 e D W) (Fin (q*l+v)) ℂ) (w:Fin D→Fin (q*l+v)→ℂ)
        (P:Matrix (Fin k) (Fin 2×PaperRows1405 e D W) ℂ),
        Function.Surjective Y.mulVec ∧ (∀j,Y.mulVec (w j)=0) ∧
        Function.Injective (paperRawQuotientTests1405 t ζ Y w (W ⟨0,hD⟩+1) P).mulVec := by
  obtain ⟨W,col,t,ζ,hTotal,ht,ht0,hζ,hKill⟩:=hSchedule
  obtain ⟨ρ,e,hE,hOrd,hMax⟩:=paper_mark_budget1405 hD W hb hTotal
  let Wₘ:=fun j=>W (markedIdx1405 (ρ j))
  let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
  let V:=fun j=>testColumn1405 (col (markedIdx1405 (ρ j)))
  have hIdeal : Function.Injective (paperDesiredTests1405 (W:=Wₘ) t ζ V₀ V).mulVec :=
    desired_rank_of_schedule1405 W col t ζ ρ hOrd hKill
  have hm' : e+(∑j,Wₘ j)+D=q*l+v := by rw [hm,show e+(∑j,Wₘ j)=b from hE]
  obtain ⟨Y,w,P,hY,hw,hRank⟩:=paper_one_side_free_quotient1405 hD Wₘ hm' hMax t ζ ht ht0 V₀ V hIdeal
  exact ⟨e,Wₘ,hE,t,ζ,ht,ht0,hζ,Y,w,P,hY,hw,hRank⟩

#print axioms paper_one_side_from_schedule1405
end
end RectangularH3.Four.V24
