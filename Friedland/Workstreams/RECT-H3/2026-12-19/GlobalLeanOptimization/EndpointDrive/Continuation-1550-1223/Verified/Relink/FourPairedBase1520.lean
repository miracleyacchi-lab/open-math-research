import FourPairedOwnSupport1520
import FourPairedRoster1520
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The actual V24 §6.17 paired base conormal. Given the source Y0 with a
nonzero full-support kernel weight, every own slice vanishes except the
annihilator of a donor's slope supported in its unique partner axis.
All source/partner labels are preserved in the physical tangent. -/
theorem paired_base_conormal1520 {B M δ l:ℕ}
    (Y:Matrix (Fin B) (Fin M) ℂ) (sel:Fin δ↪Fin M)
    (t:Fin M→ℂ) (ht:Function.Injective t)
    (hY:Function.Surjective Y.mulVec) (w:Fin M→ℂ)
    (hw:Y.mulVec w=0) (hn:∀i,w i≠0)
    (F:Matrix (Fin ((M+δ)+l)) (Fin 2×Fin (B+δ)) ℂ)
    (hAnn:∀ a:ArmIndex 2 (B+δ) ((M+δ)+l) (M+δ),
      (∑ p:Fin ((M+δ)+l)×(Fin 2×Fin (B+δ)),
        tangentMatrix (fun j h=>if h=0 then 1 else t (pairedIndex1520 sel j))
        (fun j v=>pairedY1520 (δ:=δ) Y v j)
        (fun j=>Pi.single (Fin.castAdd l j) 1) (p.2.1,p.2.2,p.1) a * F p.1 p.2)=0) :
    (∀i:Fin ((M+δ)+l),∀j:Fin (M+δ),dotProduct (F i)
      (fun p=>pairMatrix1302 (t∘pairedIndex1520 sel) (fun j v=>pairedY1520 (δ:=δ) Y v j) p j)=0) ∧
    (∀ i:Fin (M+δ),∀v:Fin (B+δ),F (Fin.castAdd l i) (0,v)+t (pairedIndex1520 sel i)*F (Fin.castAdd l i) (1,v)=0) ∧
    (∀ i:Fin (M+δ), ∀v:Fin (B+δ),
      (∀j:Fin δ, i=Fin.castAdd δ (sel j)→v≠Fin.natAdd B j) →
      ∀ h:Fin 2,F (Fin.castAdd l i) (h,v)=0) := by
  have h:=paired_own_slice_support1520 (t∘pairedIndex1520 sel)
    (fun j v=>pairedY1520 (δ:=δ) Y v j) F hAnn
  refine ⟨h.1,h.2.1,?_⟩
  intro i v hAvoid h'
  have hSpan:=paired_span_roster1520 Y sel t ht (paired_leave_one_surjective1520 Y hY w hw hn) i v hAvoid
  exact h.2.2 i v hSpan h'

#print axioms paired_base_conormal1520
end
end RectangularH3.Four.V24
