import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/- All actual local ordered-pair witnesses are placed inside ONE global
   ordinary-factor polynomial variable space. Source/receiver same-block
   uses the SAME assignments; distinct blocks use disjoint labels. The
   true B-block vanishing is built into the polynomial factor itself. -/
namespace RectangularH3.FBOriginalV24
open MvPolynomial
noncomputable section
variable {K O A B S:Type*} [CommRing K] [DecidableEq S]

abbrev BlockOrdinary (blockO:O→S) (i:S):={o:O // blockO o=i}
abbrev BlockColumn (blockB:B→S) (i:S):={b:B // blockB b=i}
abbrev BlockFactorVars (O A B:Type*) := (O×A)⊕(O×B)

def blockXPoly (o:O) (a:A):MvPolynomial (BlockFactorVars O A B) K:=X (.inl (o,a))
def blockYPoly (blockO:O→S) (blockB:B→S) (o:O) (b:B):MvPolynomial (BlockFactorVars O A B) K:=
  if blockB b=blockO o then X (.inr (o,b)) else 0

/-- Exact polynomial support in the true original B block, including at
    every common actual evaluation. Unused external variables cannot add
    any nonexistent physical factors. -/
theorem blockYPoly_supported (blockO:O→S) (blockB:B→S) (o:O) (b:B)
    (h:blockB b≠blockO o):blockYPoly (K:=K) (A:=A) blockO blockB o b=0 := by simp [blockYPoly,h]

/-- A local witness at one pair of actual blocks extends to the full
    shared polynomial variable space. The compatibility is literal on
    overlapping subtypes: in distinct blocks vacuous, in the same block
    it is the exact original same-coordinate witness, not a rank claim. -/
theorem block_pair_polynomial_lift (blockO:O→S) (blockB:B→S) (i j:S)
    (Xi:BlockOrdinary blockO i→A→K) (Yi:BlockOrdinary blockO i→BlockColumn blockB i→K)
    (Xj:BlockOrdinary blockO j→A→K) (Yj:BlockOrdinary blockO j→BlockColumn blockB j→K)
    (xSame:∀ o (hi:blockO o=i) (hj:blockO o=j),Xi ⟨o,hi⟩=Xj ⟨o,hj⟩)
    (ySame:∀ o b (hi:blockO o=i) (hj:blockO o=j) (bi:blockB b=i) (bj:blockB b=j),
      Yi ⟨o,hi⟩ ⟨b,bi⟩=Yj ⟨o,hj⟩ ⟨b,bj⟩) :
    ∃ u:BlockFactorVars O A B→K,
      (∀ o a,eval u (blockXPoly o.val a)=Xi o a) ∧
      (∀ o b,eval u (blockYPoly blockO blockB o.val b.val)=Yi o b) ∧
      (∀ o a,eval u (blockXPoly o.val a)=Xj o a) ∧
      (∀ o b,eval u (blockYPoly blockO blockB o.val b.val)=Yj o b) := by
  classical
  let x:O→A→K:=fun o a=>if hi:blockO o=i then Xi ⟨o,hi⟩ a else
    if hj:blockO o=j then Xj ⟨o,hj⟩ a else 0
  let y:O→B→K:=fun o b=>if hi:blockO o=i then
      if bi:blockB b=i then Yi ⟨o,hi⟩ ⟨b,bi⟩ else 0
    else if hj:blockO o=j then
      if bj:blockB b=j then Yj ⟨o,hj⟩ ⟨b,bj⟩ else 0
    else 0
  let u:BlockFactorVars O A B→K:=Sum.elim (fun oa=>x oa.1 oa.2) (fun ob=>y ob.1 ob.2)
  refine ⟨u,?_,?_,?_,?_⟩
  · rintro ⟨o,ho⟩ a
    rw [blockXPoly,MvPolynomial.eval_X]
    change x o a=_
    dsimp only [x]
    rw [dif_pos ho]
  · rintro ⟨o,ho⟩ ⟨b,hb⟩
    have read:blockB b=blockO o:=hb.trans ho.symm
    rw [blockYPoly,if_pos read,MvPolynomial.eval_X]
    change y o b=_
    dsimp only [y]
    rw [dif_pos ho,dif_pos hb]
  · rintro ⟨o,ho⟩ a
    rw [blockXPoly,MvPolynomial.eval_X]
    change x o a=_
    by_cases hi:blockO o=i
    · dsimp only [x]
      rw [dif_pos hi]
      exact congrFun (xSame o hi ho) a
    · dsimp only [x]
      rw [dif_neg hi,dif_pos ho]
  · rintro ⟨o,ho⟩ ⟨b,hb⟩
    have read:blockB b=blockO o:=hb.trans ho.symm
    rw [blockYPoly,if_pos read,MvPolynomial.eval_X]
    change y o b=_
    by_cases hi:blockO o=i
    · have bi:blockB b=i:=read.trans hi
      dsimp only [y]
      rw [dif_pos hi,dif_pos bi]
      exact ySame o b hi ho bi hb
    · dsimp only [y]
      rw [dif_neg hi,dif_pos ho,dif_pos hb]

#print axioms blockYPoly_supported
#print axioms block_pair_polynomial_lift
end
end RectangularH3.FBOriginalV24
