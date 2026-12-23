import ContactColumns
import Mathlib.LinearAlgebra.LinearIndependent.Defs
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators Matrix
noncomputable section

/-- General position of all at-most-l subsets of the actual third
factor points. The witness for each subset is an embedded coordinate
basis; the finitely many witnesses give one raw polynomial open. -/
theorem generic_third_subset1442 {n l:ℕ} (T:Finset (Fin n)) (hT:T.card≤l) :
    Contact.Generic (fun p:Fin n×Fin l→ℂ=>
      LinearIndependent ℂ (fun t:T=>fun a:Fin l=>p (t.val,a))) := by
  classical
  let M : Matrix (Fin l) T (MvPolynomial (Fin n×Fin l) ℂ) :=
    fun a t=>X (t.val,a)
  obtain ⟨e⟩:Nonempty (T↪Fin l):=Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let p0:Fin n×Fin l→ℂ:=fun (i,a)=>if h:i∈T then if a=e ⟨i,h⟩ then 1 else 0 else 0
  have hEntry (t u:T) : (M.map (eval p0)) (e t) u=if t=u then 1 else 0 := by
    change eval p0 (X (u.val,e t))=_
    rw [eval_X]
    change (if h:u.val∈T then if e t=e ⟨u.val,h⟩ then 1 else 0 else 0)=_
    rw [dif_pos u.property]
    simp only [show (⟨u.val,u.property⟩:T)=u from rfl,e.injective.eq_iff]
  have hI:Function.Injective (M.map (eval p0)).mulVec := by
    intro v w h
    funext t
    have ht:=congrFun h (e t)
    change (∑ u,(M.map (eval p0)) (e t) u*v u)=
      ∑ u,(M.map (eval p0)) (e t) u*w u at ht
    simp_rw [hEntry,ite_mul,one_mul,zero_mul] at ht
    rw [Finset.sum_eq_single t,Finset.sum_eq_single t] at ht
    · simpa using ht
    all_goals simp_all [eq_comm]
  apply (Contact.generic_injective M ⟨p0,hI⟩).mono
  intro p h
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro v w hVW
  apply h
  funext a
  have he:=congrFun hVW a
  simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  change (∑ t,(M.map (eval p)) a t*v t)=∑ t,(M.map (eval p)) a t*w t
  change (∑ t:T,eval p (X (t.val,a))*v t)=∑ t:T,eval p (X (t.val,a))*w t
  simpa only [eval_X,mul_comm] using he

theorem generic_all_third_gp1442 {n l:ℕ} :
    Contact.Generic (fun p:Fin n×Fin l→ℂ=>∀ T:Finset (Fin n), T.card≤l →
      LinearIndependent ℂ (fun t:T=>fun a:Fin l=>p (t.val,a))) := by
  classical
  let S:={T:Finset (Fin n)//T.card≤l}
  have hg (T:S):=generic_third_subset1442 T.val T.property
  exact (generic_forall hg).mono (fun p h T hT=>h ⟨T,hT⟩)
#print axioms generic_all_third_gp1442
end
end RectangularH3.EvenDivisor
