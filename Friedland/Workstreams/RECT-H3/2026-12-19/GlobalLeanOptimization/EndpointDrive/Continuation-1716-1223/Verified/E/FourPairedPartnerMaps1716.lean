import FourPairedRoster1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Literal original §6.22 extension of the same receiver maps P1,P2
from B0 to its δ exceptional axes. The ordinary columns are unchanged;
the s-th partner column has exactly the first-mark value and the
corresponding donor's actual P1 value plus its one tail correction.
No new independent partner copies of P1 or P2 are introduced. -/
theorem paired_partner_maps1716 {B M δ k:ℕ}
    (Y:Matrix (Fin B) (Fin M) ℂ) (sel:Fin δ↪Fin M)
    (P1 P2:Matrix (Fin k) (Fin B) ℂ)
    (firstMark tail:Fin δ→Fin k→ℂ) (ρ:ℂ) :
    ∃ (P1' P2':Matrix (Fin k) (Fin (B+δ)) ℂ),
      (∀i j,P1' i (Fin.castAdd δ j)=P1 i j) ∧
      (∀i j,P2' i (Fin.castAdd δ j)=P2 i j) ∧
      (∀i,P1'.mulVec (fun h=>pairedY1520 Y h (Fin.castAdd δ i))=
        P1.mulVec (fun h=>Y h i)) ∧
      (∀i,P2'.mulVec (fun h=>pairedY1520 Y h (Fin.castAdd δ i))=
        P2.mulVec (fun h=>Y h i)) ∧
      (∀s,P1'.mulVec (fun h=>pairedY1520 Y h (Fin.natAdd M s))=firstMark s) ∧
      (∀s,P2'.mulVec (fun h=>pairedY1520 Y h (Fin.natAdd M s))=
        P1'.mulVec (fun h=>pairedY1520 Y h (Fin.castAdd δ (sel s)))+
          ρ • tail s) := by
  classical
  let P1':Matrix (Fin k) (Fin (B+δ)) ℂ:=fun h=>Fin.addCases (P1 h) (fun s=>firstMark s h)
  let P2':Matrix (Fin k) (Fin (B+δ)) ℂ:=fun h=>Fin.addCases (P2 h)
    (fun s=>P1.mulVec (fun v=>Y v (sel s)) h+ρ*tail s h)
  have h1(i:Fin M):P1'.mulVec (fun h=>pairedY1520 Y h (Fin.castAdd δ i))=
      P1.mulVec (fun h=>Y h i):=by
    funext h
    change (∑ v,P1' h v*pairedY1520 Y v (Fin.castAdd δ i))=_
    rw [Fin.sum_univ_add]
    simp only [P1',pairedY1520,Fin.addCases_left,Fin.addCases_right,mul_zero,Finset.sum_const_zero,add_zero]
    rfl
  have h2(i:Fin M):P2'.mulVec (fun h=>pairedY1520 Y h (Fin.castAdd δ i))=
      P2.mulVec (fun h=>Y h i):=by
    funext h
    change (∑ v,P2' h v*pairedY1520 Y v (Fin.castAdd δ i))=_
    rw [Fin.sum_univ_add]
    simp only [P2',pairedY1520,Fin.addCases_left,Fin.addCases_right,mul_zero,Finset.sum_const_zero,add_zero]
    rfl
  refine ⟨P1',P2',fun _ _=>by simp [P1'],fun _ _=>by simp [P2'],h1,h2,?_,?_⟩
  · intro s
    funext h
    change (∑ v,P1' h v*pairedY1520 Y v (Fin.natAdd M s))=firstMark s h
    simp [pairedY1520,mul_ite,P1']
  · intro s
    rw [h1]
    funext h
    change (∑ v,P2' h v*pairedY1520 Y v (Fin.natAdd M s))=_
    simp [pairedY1520,mul_ite,P2']

#print axioms paired_partner_maps1716
end
end RectangularH3.Four.V24
