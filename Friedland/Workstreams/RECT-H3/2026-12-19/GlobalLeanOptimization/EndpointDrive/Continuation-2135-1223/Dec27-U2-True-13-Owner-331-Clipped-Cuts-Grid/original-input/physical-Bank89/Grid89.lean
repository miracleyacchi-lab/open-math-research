import Total89
import Arithmetic89
import Gate29
import U2Wide29
open RectangularH3 RectangularH3.PaperPencil RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.Bank29
set_option maxHeartbeats 4000000

/-- Geometric realization of (89) by the balanced quota, with j=k-1. -/
theorem real89 {a b r j:ℕ} (hj:0<j) (ka:j+1<a) (ab:a≤b) (rr:r≤a*b)
    (ok:Feasible a b (a*b-r) j) (mark:Fin (j+1) ↪ Fin r) (O:Type) :
    Paper721ActualWholeAliasedBank1753 a b r O (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark := by
  obtain ⟨q,totalq,positive,fit⟩:=ratios (by omega:1<b) ok
  exact offer89 hj ka ab rr q totalq positive fit mark O

def Accept89 (a b c j : ℕ) : Prop :=
  7≤a ∧ j+1<a ∧ Feasible a b (deficit a b c) j ∧
  (Test a b c (expected a b c) (j+1) ∨ V24U2.Test a b c (expected a b c) (j+1))

instance (a b c j:ℕ) : Decidable (Accept89 a b c j) := by unfold Accept89;infer_instance

theorem apply89 {a b c j : ℕ} (s:Strict a b c) (ok:Accept89 a b c j) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨ha,ka,fit,t⟩:=ok
  have ab:=s.ordered₁
  have bc:=s.ordered₂
  have hj:0<j:=by rcases t with t|t <;> have h:=t.1 <;> omega
  have lo:L a b≤c:=t.elim (fun n=>Nat.le_of_lt n.2.2.2.2.2.2.2.1)
    (fun n=>Nat.le_of_lt n.2.2.2.1)
  obtain ⟨cr,rr,_⟩:=paper_third_rank_range_p60 ha ab lo s.upper.le
  have br:=bc.le.trans cr
  have z:=paper_expected_two_rank_bounds_p60 (a:=a) (b:=b) (c:=c) (by omega) (by omega) lo rr
  let mark:=Fin.castLEEmb (ka.le.trans (ab.trans br))
  have pay:=real89 hj ka ab rr fit mark (Fin (expected a b c-c))
  exact t.elim (fun n=>grid (by omega) rr cr (ab.trans br) br ab z.1 n mark pay)
    (fun n=>V24U2.gridCuts ab (ab.trans br) br rr cr z.1 n mark pay)

def by89 : Scope := fun a b c=>∃ j,Accept89 a b c j
theorem valid89 : Valid by89 := by
  rintro a b c s ⟨j,p⟩
  exact apply89 s p

theorem middle532 : GridSpan 13 65 129 532 :=
  apply89 (a:=13) (b:=65) (c:=129) (j:=6) (by constructor <;> decide) (by decide +kernel)
theorem high1120 : GridSpan 13 130 277 1120 :=
  apply89 (a:=13) (b:=130) (c:=277) (j:=6) (by constructor <;> decide) (by decide +kernel)
theorem clip648 : GridSpan 15 65 154 648 :=
  apply89 (a:=15) (b:=65) (c:=154) (j:=5) (by constructor <;> decide) (by decide +kernel)

#print axioms real89
#print axioms valid89
#print axioms middle532
#print axioms high1120
#print axioms clip648
end RectangularH3.Bank29
