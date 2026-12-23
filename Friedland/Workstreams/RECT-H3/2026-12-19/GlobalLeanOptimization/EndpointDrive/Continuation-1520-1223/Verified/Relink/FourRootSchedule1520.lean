import FourWholeCheckFromRoster1405
import FourContigFromRoster1442
import FourActualRootRoster1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

theorem root_schedule1520 {l q v k D:ℕ}
    (hl:0<l) (hq:0<q) (hv:v<l) (hD:0<D)
    (hk:D+2≤k) (hcap:k*l≤(D+2)*(q*l+v)) :
    ∃ (W:Fin (D+2)→ℕ) (col:∀j:Fin (D+2),Fin (W j)→Fin k)
      (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      ((∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (⟨0,by omega⟩) ∧ 2≤W (⟨1,by omega⟩))) ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑s:Fin (W j),t i^s.val*X (col j s) x)=0)→X=0 := by
  obtain ⟨β,t,ζ,hβ,ht,ht0,hζ,hInterp⟩:=actual_root_roster1405 hq hv
  by_cases hwhole:k≤q*(D+2)
  · obtain ⟨W,col,hW,hSum,hKill⟩:=whole_check_from_roster1405 hq hv (by omega : 0<D+2) hk hwhole β t ζ hβ hInterp
    exact ⟨W,col,t,ζ,.inl hSum,ht,ht0,hζ,hKill⟩
  · obtain ⟨W,col,hW0,hW1,hSum,hKill⟩:=contiguous_check_from_roster1442 hl hq hv (by omega : 3≤D+2) (by omega : q*(D+2)<k) hcap β t ζ hβ hInterp
    exact ⟨W,col,t,ζ,.inr ⟨by omega,hW0,hW1⟩,ht,ht0,hζ,hKill⟩

#print axioms root_schedule1520
end
end RectangularH3.Four.V24
