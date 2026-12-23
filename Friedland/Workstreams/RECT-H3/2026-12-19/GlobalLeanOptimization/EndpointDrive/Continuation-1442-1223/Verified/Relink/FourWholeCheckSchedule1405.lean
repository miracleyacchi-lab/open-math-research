import FourWholeCheckFromRoster1405
import FourActualRootRoster1405
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- In the whole-column branch of V24 6.11, assign every original column
exactly once to a row of width at most q; the common actual roots and
covectors kill the same unknown X on all rows. No independent duplicate
copy of a column is supplied. -/
theorem whole_check_schedule1405 {l q v k d:ℕ} (hq:0<q) (hvl:v<l)
    (hd:0<d) (hk:d≤k) (hcap:k≤q*d) :
    ∃ (W:Fin d→ℕ) (col:∀j:Fin d,Fin (W j)→Fin k)
      (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      (∀j,0<W j ∧ W j≤q) ∧ (∑j,W j)=k ∧
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0) → X=0 := by
  obtain ⟨β,t,ζ,hβ,ht,ht0,hζ,hInterp⟩:=actual_root_roster1405 hq hvl
  obtain ⟨W,col,hW,hSum,hKill⟩:=whole_check_from_roster1405 hq hvl hd hk hcap β t ζ hβ hInterp
  exact ⟨W,col,t,ζ,hW,hSum,ht,ht0,hζ,hKill⟩

#print axioms whole_check_schedule1405
end
end RectangularH3.Four.V24
