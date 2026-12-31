import FAV24IncidenceAdjBankSpanV3_2039
import FAV24IncidenceSupportV2_2039
open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r:Nat} (P:IncPlan a b r)

def incLocalTailD (i:Fin a) (j:Fin (P.M i)) :
 Matrix (ArmIndex a b c r⊕IncQ P) (Fin (P.d i)) ℂ :=
 fun col h=>incTailVector P (c:=c) i j h col
def incLocalTailV (Y:Fin r→Fin b→ℂ) (i:Fin a) (j:Fin (P.M i)) :
 Matrix (IncRows P i) (Fin (P.d i)) ℂ :=
 fun row h=>incTailLocal P Y i j h row
def incLocalTailBank (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ) (i:Fin a) (j:Fin (P.M i)) :
 Matrix (ArmIndex a b c r⊕IncQ P) (Fin (P.d i)) ℂ :=
 fun col h=>incTailK P Y Z i j h col

theorem incLocalTailBank_eq (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) :
 incLocalTailBank P Y Z i j=
 (incLocalA P Y i j).det • incLocalTailD P (c:=c) i j -
  incLocalC P Z i j*(incLocalA P Y i j).adjugate*incLocalTailV P Y i j :=
 incAdjBankCols (incLocalA P Y i j) (incLocalC P Z i j)
   (incLocalTailD P (c:=c) i j) (incLocalTailV P Y i j)

theorem incLocalTailBank_span (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (x:IncRows P i→ℂ) (w:Fin (P.d i)→ℂ)
 (hn:(incLocalA P Y i j).det≠0)
 (hc:(incLocalA P Y i j).mulVec x+(incLocalTailV P Y i j).mulVec w=0) :
 (incLocalTailBank P Y Z i j).mulVec ((incLocalA P Y i j).det⁻¹ • w) =
 (incLocalC P Z i j).mulVec x+(incLocalTailD P (c:=c) i j).mulVec w := by
 rw [incLocalTailBank_eq]
 exact incAdjBankSpan (incLocalA P Y i j) (incLocalC P Z i j)
    (incLocalTailD P (c:=c) i j) (incLocalTailV P Y i j) x w hn hc

theorem incLocalSpecialBank_read (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (t:TensorIndex a b c) (h:Fin (P.d i)) :
 (incPerturb P Y Z*incLocalTailBank P Y Z i j) t h=incSpecialCols P Y Z t ⟨i,j,h⟩ := rfl

private theorem incTailColMem {I J:Type*} [Fintype J] (T:Matrix I J ℂ) (j:J) :
 (fun i=>T i j)∈T.mulVecLin.range := by
 classical
 refine ⟨Pi.single j 1,?_⟩
 ext i
 simp [Matrix.mulVec]

theorem incLocalSpecialCombination_mem (Y:Fin r→Fin b→ℂ) (Z:Fin r→Fin c→ℂ)
 (i:Fin a) (j:Fin (P.M i)) (w:Fin (P.d i)→ℂ) :
 (incPerturb P Y Z).mulVec ((incLocalTailBank P Y Z i j).mulVec w)∈(incIdeal P Y Z).mulVecLin.range := by
 classical
 let T:=incIdeal P Y Z
 have he:(incPerturb P Y Z).mulVec ((incLocalTailBank P Y Z i j).mulVec w)=
       ∑h:Fin (P.d i),w h • (fun t=>T t (.inr ⟨i,j,h⟩)) := by
   funext t
   rw [Matrix.mulVec_mulVec]
   simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   apply Finset.sum_congr rfl
   intro h _
   change (incPerturb P Y Z*incLocalTailBank P Y Z i j) t h*w h=
     w h*incSpecialCols P Y Z t ⟨i,j,h⟩
   rw [incLocalSpecialBank_read,mul_comm]
 rw [he]
 exact Submodule.sum_mem _ (fun h _=>Submodule.smul_mem _ _ (incTailColMem T _))

#print axioms incLocalTailBank_eq
#print axioms incLocalTailBank_span
#print axioms incLocalSpecialBank_read
#print axioms incLocalSpecialCombination_mem
end
end RectangularH3.FA2039S
