import FourEpsilonReadback1405
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
/-- The free-quotient test is a nonempty generic condition on the same
P coordinates, not on independent copies for different labels. This is
what is needed to intersect it with the real pencil kernel condition. -/
theorem paper_quotient_rank_generic1405 {R:Type*} [Fintype R] {D m k l:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (R) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ)
    (h:∃ P:Matrix (Fin k) (Fin 2×R) ℂ,
      Function.Injective (paperRawQuotientTests1405 t ζ Y w u P).mulVec) :
    Contact.Generic (fun p:(Fin k×(Fin 2×R))→ℂ=>
        Function.Injective (paperRawQuotientTests1405 t ζ Y w u (fun r x=>p (r,x))).mulVec) := by
  classical
  let σ:=Fin k×(Fin 2×R)
  let T:Matrix (PaperTestRows1405 D m) (Fin k×Fin l) (MvPolynomial σ ℂ):=
    fun row rx=>(match row.1 with
      | .inl h=>∑ z,X (rx.1,(h,z))*C (Y z row.2)
      | .inr j=>∑ z,X (rx.1,(0,z))*C (markedMoment1405 t Y w u j row.2 z))*C (ζ row.2 rx.2)
  have hEval (p:σ→ℂ):T.map (eval p)=paperRawQuotientTests1405 t ζ Y w u (fun r x=>p (r,x)) := by
    ext ⟨row,i⟩ ⟨r,x⟩
    change eval p (T (row,i) (r,x))=paperRawQuotientTests1405 t ζ Y w u (fun r x=>p (r,x)) (row,i) (r,x)
    cases row <;> simp only [T,paperRawQuotientTests1405,map_mul,map_sum,eval_X,eval_C]
  obtain ⟨P,hP⟩:=h
  have hGen:=Contact.generic_injective T ⟨fun ⟨r,z⟩=>P r z,by rw [hEval];exact hP⟩
  exact hGen.mono (fun p hp=>by rw [hEval] at hp;exact hp)

#print axioms paper_quotient_rank_generic1405
end
end RectangularH3.Four.V24
