import Paper678
namespace RectangularH3.Upper.Ridge
open Move Link Paper89 Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14500000
set_option maxRecDepth 128000
variable {a b c j : ℕ}

def ready679 (a b c j : ℕ) :=
  48≤a ∧ a≤b ∧ L a b<c ∧ 6*L a b<deficit a b c ∧ 6≤j+1 ∧
    2*j≤b ∧ deficit a b c+(j+2)≤expected a b c ∧
    ticket654 a b (deficit a b c) j ∧ test678 (L a b) (deficit a b c) c (j+1)
instance (a b c j : ℕ) : Decidable (ready679 a b c j) := by
  unfold ready679;infer_instance

theorem supply679 (ok : ready679 a b c j) :
    (∃ q:Fin b → ℕ, (∑ i,q i)=deficit a b c+(j+1) ∧ (∀ i,0<q i) ∧ Plan a b j q) ∧
    ¬profile678 (L a b) (deficit a b c) c (expected a b c) (j+1) := by
  obtain ⟨ha,ab,lo,big,hj,_,_,pay,t⟩ := ok
  have ll : L a b+2=a+b := by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b := by
    nlinarith only [(rawVolume (by omega) ab lo.le).1,congrArg (fun i=>c*i) eq]
  exact ⟨spend654 pay,paper678 (by omega) (by omega) lo price (by omega) t⟩

/-- The outstanding geometric implication. The old cycleGrid49 requires an
    additional all-width test. It is not assumed to establish this implication. -/
def obstruction679 (T : Whole) := ∀ {a b c j : ℕ}, Strict a b c → ready679 a b c j →
    let r:=expected a b c
    let k:=j+1
    ∀ mark : Fin k ↪ Fin r,
      T a b r (Fin (r-c)) (Fin k) (Fin (a-k)) (Fin (b-k)) mark →
      ¬GridSpan a b c r → profile678 (L a b) (deficit a b c) c r k

theorem use679 (T : Whole) (provider : offer T) (geometry : obstruction679 T)
    (st : Strict a b c) (ok : ready679 a b c j) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨⟨q,qt,po,fit⟩,no⟩:=supply679 ok
  have orig := ok
  obtain ⟨ha,ab,lo,big,hj,_,cost,pay,_⟩ := ok
  have jl : j+1<a := pay.2.1
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  let mark:=Fin.castLEEmb (by omega : j+1≤expected a b c)
  by_contra bad
  exact no (geometry st orig mark (provider (by omega) jl ab rr q qt po fit mark _) bad)

theorem paidInputs679 : ready679 48 48 289 7 ∧ ready679 48 48 208 9 := by decide +kernel

theorem largeLoss679 :
    (∃ q:Fin 48 → ℕ, (∑ i,q i)=717+10 ∧ (∀ i,0<q i) ∧ Plan 48 48 9 q) ∧
    ¬profile678 94 717 208 1587 10 := supply679 paidInputs679.2
#print axioms supply679
#print axioms use679
#print axioms paidInputs679
#print axioms largeLoss679
end RectangularH3.Upper.Ridge
