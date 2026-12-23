import GaleUniformPeriod2258
namespace RectangularH3.GeneralS1
open scoped BigOperators
/-- Exact finite capacity partition, no uniform divisibility assumption. -/
theorem period_partition1015 {r k n : ℕ} (h : r≤k*n) :
 ∃ w : Fin k→ℕ, (∑ t,w t)=r ∧ ∀ t,w t≤n := by
 have hcard : Fintype.card (Fin r)≤Fintype.card (Fin k×Fin n) := by simpa using h
 obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
 let S (t : Fin k) := {i : Fin r // (e i).1=t}
 let w (t : Fin k) := Fintype.card (S t)
 let es : (Σ t,S t) ≃ Fin r :=
   ⟨fun p=>p.2.val, fun i=>⟨(e i).1,⟨i,rfl⟩⟩, by
     rintro ⟨t,i,hi⟩
     subst t
     rfl,fun _=>rfl⟩
 refine ⟨w,?_,?_⟩
 · have hh := Fintype.card_congr es
   simpa [w,Fintype.card_sigma] using hh
 · intro t
   have hi : Function.Injective (fun i : S t=>(e i.val).2) := by
     intro i j he
     apply Subtype.ext
     apply e.injective
     exact Prod.ext (i.property.trans j.property.symm) he
   simpa [w] using Fintype.card_le_of_injective _ hi
#print axioms period_partition1015
end RectangularH3.GeneralS1
