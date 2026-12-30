import FBCommonPolynomialSurjV3
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Card

/- The receiver is always a genuine original rank-one radial family.
   For each source group, a possibly different coordinate specialization
   proves the relevant target span; common polynomial surjectivity then
   supplies one simultaneous target tuple. This does not prescribe an
   arbitrary quotient or a separate target for each group. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {K A B G:Type*} [Field K]
variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B]
variable {q s:ℕ}

abbrev qrTargetVars2039 (q:ℕ) (A B:Type*) := (Fin q×A)⊕(Fin q×B)

def qrTargetRadialPoly2039 (fixed:Fin s↪A×B) :
    Matrix (Fin q⊕Fin s) (A×B) (MvPolynomial (qrTargetVars2039 q A B) K)
  | .inl u,d => X (.inl (u,d.1))*X (.inr (u,d.2))
  | .inr i,d => if d=fixed i then 1 else 0

def qrTargetSpanPoly2039 (fixed:Fin s↪A×B) (good:Finset (A×B)) :
    Matrix (A×B) ((Fin q⊕Fin s)⊕↥good) (MvPolynomial (qrTargetVars2039 q A B) K)
  | d,.inl p => qrTargetRadialPoly2039 fixed p d
  | d,.inr x => if d=x.val then 1 else 0

/-- Surjectivity by selected literal coordinate columns, without a
    rank algorithm or a user-supplied arbitrary inverse. -/
theorem qrOntoOfUnitColumns2039 {D P:Type*} [Fintype D] [Fintype P] [DecidableEq D]
    (M:Matrix D P K) (choose:D→P) (h:∀d e,M e (choose d)=if e=d then 1 else 0):
    Function.Surjective M.mulVec := by
  classical
  intro w
  let v:P→K:=fun p=>∑ d:D,if choose d=p then w d else 0
  refine ⟨v,?_⟩
  funext e
  change (∑ p:P,M e p*v p)=w e
  simp only [v, Finset.mul_sum]
  rw [Finset.sum_comm]
  have eq (d:D) : (∑ p:P,M e p*(if choose d=p then w d else 0)) =
      M e (choose d)*w d := by
    rw [Finset.sum_eq_single (choose d)]
    · simp
    · intro p _ ne; simp [Ne.symm ne]
    · simp
  simp only [eq,h]
  rw [Finset.sum_eq_single e]
  · simp
  · intro d _ ne; simp [Ne.symm ne]
  · simp

/-- One exact target sample for a single genuinely accessible set of
    coordinate cells. Only ordinary labels in the complement are assigned;
    the common target radial tuple is allowed to vary in all its actual
    original rank-one variables. -/
theorem qrTargetSpanSample2039 (fixed:Fin s↪A×B) (good:Finset (A×B))
    (capacity:Nat.card {d:A×B // d∉good ∧ d∉Set.range fixed}≤q):
    ∃ u:qrTargetVars2039 q A B→K,
      Function.Surjective ((qrTargetSpanPoly2039 fixed good).map (eval u)).mulVec := by
  classical
  let Outside:Type _ := {d:A×B // d∉good ∧ d∉Set.range fixed}
  let e:Outside↪Fin q := (Fintype.equivFin Outside).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card Outside≤q by simpa [Nat.card_eq_fintype_card,Outside] using capacity))
  let label:Fin q→Option (A×B):=fun i=>
    if h:∃d:Outside,e d=i then some (Classical.choose h).val else none
  have label_e (d:Outside):label (e d)=some d.val := by
    have h:∃d':Outside,e d'=e d:=⟨d,rfl⟩
    simp only [label,dif_pos h]
    have eq:e (Classical.choose h)=e d:=Classical.choose_spec h
    rw [e.injective eq]
  let u:qrTargetVars2039 q A B→K:=Sum.elim
    (fun p=>match label p.1 with | some d=>if p.2=d.1 then 1 else 0 | none=>0)
    (fun p=>match label p.1 with | some d=>if p.2=d.2 then 1 else 0 | none=>0)
  let j:A×B→(Fin q⊕Fin s)⊕↥good:=fun d=>
    if h:d∈good then .inr ⟨d,h⟩
    else if hf:d∈Set.range fixed then .inl (.inr (Classical.choose hf))
    else .inl (.inl (e ⟨d,h,hf⟩))
  refine ⟨u,qrOntoOfUnitColumns2039 _ j ?_⟩
  intro d p
  by_cases hd:d∈good
  · simp [j,hd,qrTargetSpanPoly2039]
  · by_cases hf:d∈Set.range fixed
    · have eh:fixed (Classical.choose hf)=d:=Classical.choose_spec hf
      have hj:j d=.inl (.inr (Classical.choose hf)):=by
        dsimp only [j]
        rw [dif_neg hd,dif_pos hf]
      change eval u (qrTargetSpanPoly2039 fixed good p (j d))=_
      rw [hj]
      change eval u (if p=fixed (Classical.choose hf) then 1 else 0)=_
      rw [eh]
      by_cases he:p=d <;> simp [he]
    · simp only [j,dif_neg hd,dif_neg hf,Matrix.map_apply,qrTargetSpanPoly2039,
        qrTargetRadialPoly2039,map_mul,eval_X,u,Sum.elim_inl,Sum.elim_inr,label_e]
      by_cases h1:p.1=d.1 <;> by_cases h2:p.2=d.2 <;>
        simp [h1,h2,Prod.ext_iff]


#print axioms qrOntoOfUnitColumns2039
#print axioms qrTargetSpanSample2039
end
end RectangularH3.FBOriginalV24
