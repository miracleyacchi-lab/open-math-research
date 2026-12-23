import EvenDivisorJointEq24Consume1550
namespace RectangularH3.EvenDivisor
open Matrix RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section
theorem joint_eq24_tail_zero1550 {R m B k l q N:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (G:Fin q→Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (w:Fin R→Fin m→PriorCols1550 m q→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) ℂ)
    (F:Form1442 l k) (x:Fin m→Fin q→Fin k→ℂ)
    (ε:ℂ) (he:ε≠0)
    (hW:∀j i,(priorTest1550 t Y G i).mulVec (w j i)=0)
    (hOrd:∀ h:Fin 2,∀ i,dotProduct (F (ζ i)) (fun r=>∑ b,P r (h,b)*Y b i)=0)
    (hPriorOrd:∀ i g h,dotProduct (x i g) (fun r=>∑ b,G g r (h,b)*Y b i)=0)
    (hEq24:∀ i (v:Fin m→ℂ),Y.mulVec v=0→
      (∑ g,dotProduct (x i g) (fun r=>∑ b,G g r (0,b)*(Y.mulVec (fun j=>t j*v j)) b))+
        ε*dotProduct (F (ζ i)) (fun r=>∑ b,P r (0,b)*
          markedMoment1405 t Y (fun _ :Fin 1=>v) u 0 i b)=0) (z:Fin N→Fin l→ℂ) (y:Fin N→Fin B→ℂ)
    (hExtra:∀ i,dotProduct (F (z i)) (evenPencilBlock1442 P 0*ᵥy i)=0 ∧
      dotProduct (F (z i)) (evenPencilBlock1442 P 1*ᵥy i)=0)
    (hTail:prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u P))
      (evenPencilBlock1442 P 0).mulVecLin (evenPencilBlock1442 P 1).mulVecLin z y N=⊥) : F=0 := by
  have hF:=joint_eq24_consume1550 t ζ Y G w u P F x ε he hW hOrd hPriorOrd hEq24
  have hmem: F∈prefixSolution1442 (markedResidual1520 (jointTests1550 t ζ Y w u P))
      (evenPencilBlock1442 P 0).mulVecLin (evenPencilBlock1442 P 1).mulVecLin z y N :=
    (prefixSolution_mem1442 _ _ _ z y N F).mpr ⟨hF,fun i _=>hExtra i⟩
  rw [hTail] at hmem
  simpa using hmem
#print axioms joint_eq24_tail_zero1550
end
end RectangularH3.EvenDivisor
