import Table680
namespace RectangularH3.Upper.Ridge
open Move Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 128000

def assigned681 (T : Whole) (a b c j : ℕ) :=
  let k:=j+1
  let r:=expected a b c
  (∀ (mark : Fin k ↪ Fin r) (O : Type), T a b r O (Fin k) (Fin (a-k)) (Fin (b-k)) mark) ∧
    ¬ profile678 (L a b) (deficit a b c) c r k

theorem physical681 (T : Whole) (provider : offer T) {a b c j : ℕ} (ok : ready679 a b c j) :
    assigned681 T a b c j := by
  obtain ⟨⟨q,qt,po,fit⟩,no⟩:=supply679 ok
  obtain ⟨ha,ab,_,big,hj,_,_,pay,_⟩ := ok
  have ll : L a b+2=a+b := by unfold L;omega
  have rr : expected a b c≤a*b := by unfold deficit at big;omega
  exact ⟨provider (by omega) pay.2.1 ab rr q qt po fit,no⟩

theorem all681 (T : Whole) (provider : offer T) :
    ∀ x∈Table680.table,assigned681 T x.a x.b x.c x.j :=
  fun x hx=>physical681 T provider (Table680.checked x hx)

#print axioms physical681
#print axioms all681
end RectangularH3.Upper.Ridge
