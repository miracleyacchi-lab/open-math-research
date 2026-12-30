import FBV4DistinctPair1AuxEquationsV3_2039
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/- SOURCE ONLY. The one actual affine source family of distinct pair1.
Independent variables are true nonleader tail rows, all marked rows,
per-label marked B α, and per-group ordinary B θ. The actual source X/Y
polynomials obey group-tail sum zero by construction. Not SAME's groupwise
α; no synthetic matrix coordinates or numerical witness. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev DP1Tail2039 := Fin 19
abbrev DP1Mark2039 := Fin 6
abbrev DP1Free2039 := DP1Tail2039×DP1Color2039
abbrev DP1Var2039 := ((DP1Nonleader2039×DP1Tail2039)⊕(DP1Label2039×DP1Mark2039))⊕
  (DP1Label2039⊕(DP1Group2039×DP1Color2039))
abbrev DP1Poly2039 := MvPolynomial DP1Var2039 ℂ

def dp1TailVar2039 (u : DP1Nonleader2039) (t : DP1Tail2039) : DP1Var2039 :=
  .inl (.inl (u,t))
def dp1MarkVar2039 (l : DP1Label2039) (i : DP1Mark2039) : DP1Var2039 :=
  .inl (.inr (l,i))
def dp1AlphaVar2039 (l : DP1Label2039) : DP1Var2039 := .inr (.inl l)
def dp1ThetaVar2039 (g : DP1Group2039) (c : DP1Color2039) : DP1Var2039 := .inr (.inr (g,c))

def dp1TailLift2039 (t : DP1Tail2039) : DP1A2039 := ⟨6+t.val,by omega⟩
def dp1MarkLift2039 (i : DP1Mark2039) : DP1A2039 := ⟨i.val,by omega⟩
def dp1OrdLift2039 (c : DP1Color2039) : DP1B2039 := ⟨c.val+1,by omega⟩

/-- The actual source coordinate, with true group tail-sum-zero built in. -/
def dp1PolyX2039 (l : DP1Label2039) (a : DP1A2039) : DP1Poly2039 :=
  if h:a.val<6 then X (dp1MarkVar2039 l ⟨a.val,h⟩) else
    let t:DP1Tail2039:=⟨a.val-6,by omega⟩
    match l with
    | .inl u=>X (dp1TailVar2039 u t)
    | .inr g=> -(∑ s:DP1Unused2039 g,X (dp1TailVar2039 ⟨g,s⟩ t))

def dp1PolyY2039 (l : DP1Label2039) (j : DP1B2039) : DP1Poly2039 :=
  if h:j.val=0 then X (dp1AlphaVar2039 l) else
    X (dp1ThetaVar2039 (dp1GroupOf2039 l) ⟨j.val-1,by omega⟩)

/-- Actual source assignment for the explicit q6 auxiliary witness. -/
def dp1AuxPoint2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) : DP1Var2039→ℂ
  | .inl (.inl (u,t))=>dp1AuxX2039 b (.inl u) (dp1TailLift2039 t)
  | .inl (.inr (l,i))=>dp1AuxX2039 b l (dp1MarkLift2039 i)
  | .inr (.inl l)=>alpha l
  | .inr (.inr (g,c))=>if dp1Color2039 g=c then 1 else 0

theorem dp1PolyXAux2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) (l : DP1Label2039) (a : DP1A2039) :
    MvPolynomial.eval (dp1AuxPoint2039 b alpha) (dp1PolyX2039 l a)=dp1AuxX2039 b l a := by
  unfold dp1PolyX2039
  split
  next h=>
    rw [MvPolynomial.eval_X] <;> rfl
  next h=>
    let t : DP1Tail2039:=⟨a.val-6,by omega⟩
    have heq:dp1TailLift2039 t=a:=by
      apply Fin.ext
      change 6+(a.val-6)=a.val
      omega
    cases l with
    | inl u=>
      change MvPolynomial.eval (dp1AuxPoint2039 b alpha) (X (dp1TailVar2039 u t))=_
      rw [MvPolynomial.eval_X]
      change dp1AuxX2039 b (.inl u) (dp1TailLift2039 t)=_
      rw [heq]
    | inr g=>
      change MvPolynomial.eval (dp1AuxPoint2039 b alpha)
        (-(∑ s:DP1Unused2039 g,X (dp1TailVar2039 ⟨g,s⟩ t)))=_
      rw [map_neg,map_sum]
      simp only [MvPolynomial.eval_X,dp1TailVar2039,dp1AuxPoint2039,heq]
      have hz:=dp1AuxGroupTailSum2039 (K:=ℂ) b g a (by omega)
      linear_combination -hz

theorem dp1PolyYAux2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ) (l : DP1Label2039) (j : DP1B2039) :
    MvPolynomial.eval (dp1AuxPoint2039 b alpha) (dp1PolyY2039 l j)=dp1AuxY2039 alpha l j := by
  unfold dp1PolyY2039
  split
  next h=>
    have eq:j=0:=Fin.ext h
    rw [MvPolynomial.eval_X]
    change alpha l=dp1AuxY2039 alpha l j
    exact eq.symm ▸ (dp1AuxYMark2039 alpha l).symm
  next h=>
    let c:DP1Color2039:=⟨j.val-1,by omega⟩
    have eq:dp1OrdLift2039 c=j:=by
      apply Fin.ext
      change j.val-1+1=j.val
      omega
    change MvPolynomial.eval (dp1AuxPoint2039 b alpha) (X (dp1ThetaVar2039 (dp1GroupOf2039 l) c))=_
    rw [MvPolynomial.eval_X]
    change (if dp1Color2039 (dp1GroupOf2039 l)=c then 1 else 0)=dp1AuxY2039 alpha l j
    rw [←eq]
    exact (dp1AuxYOrd2039 alpha l c).symm

theorem dp1PolyTailGroupSum2039 (g : DP1Group2039) (t : DP1Tail2039) :
    (∑ s:DP1Unused2039 g,dp1PolyX2039 (.inl ⟨g,s⟩) (dp1TailLift2039 t))+
      dp1PolyX2039 (.inr g) (dp1TailLift2039 t)=0 := by
  have h:¬(dp1TailLift2039 t).val<6:=by
    change ¬6+t.val<6
    omega
  have eq:(⟨(dp1TailLift2039 t).val-6,by have ht:=t.isLt;change 6+t.val-6<19;omega⟩:DP1Tail2039)=t:=by
    apply Fin.ext
    change 6+t.val-6=t.val
    omega
  simp only [dp1PolyX2039,dif_neg h,eq]
  ring

theorem dp1PolyYOrd2039 (l : DP1Label2039) (c : DP1Color2039) :
    dp1PolyY2039 l (dp1OrdLift2039 c)=X (dp1ThetaVar2039 (dp1GroupOf2039 l) c) := by
  unfold dp1PolyY2039
  rw [dif_neg (show ¬(dp1OrdLift2039 c).val=0 by change ¬c.val+1=0;omega)] <;> rfl

/-- Literal physical free product columns, top restriction available for
shared accepted group-free normalization. -/
def dp1PolyAFull2039 : Matrix DP1Label2039 DP1Free2039 DP1Poly2039 :=
  fun l u=>dp1PolyX2039 l (dp1TailLift2039 u.1)*dp1PolyY2039 l (dp1OrdLift2039 u.2)

def dp1PolyAFree2039 : Matrix DP1Nonleader2039 DP1Free2039 DP1Poly2039 :=
  fun u v=>dp1PolyAFull2039 (.inl u) v

theorem dp1PolyAGroupZero2039 (g : DP1Group2039) (u : DP1Free2039) :
    (∑ s:DP1Unused2039 g,dp1PolyAFull2039 (.inl ⟨g,s⟩) u)+
      dp1PolyAFull2039 (.inr g) u=0 := by
  simp only [dp1PolyAFull2039,dp1PolyYOrd2039,dp1GroupOf2039]
  rw [← Finset.sum_mul,← add_mul,dp1PolyTailGroupSum2039,zero_mul]

/-- Literal γ weights: actual private tail × source marked-B products.
These have physical receiver owner e0 only. -/
def dp1PolyGamma2039 : Matrix DP1Group2039 DP1Tail2039 DP1Poly2039 :=
  fun g t=>(∑ s:DP1Unused2039 g,
    dp1PolyX2039 (.inl ⟨g,s⟩) (dp1TailLift2039 t)*dp1PolyY2039 (.inl ⟨g,s⟩) 0)+
    dp1PolyX2039 (.inr g) (dp1TailLift2039 t)*dp1PolyY2039 (.inr g) 0

/-- Marked private source group weights; exact sums of real products. -/
def dp1PolyMoment2039 (g : DP1Group2039) (i : DP1A2039) (c : DP1Color2039) : DP1Poly2039 :=
  (∑ s:DP1Unused2039 g,
    dp1PolyX2039 (.inl ⟨g,s⟩) i*dp1PolyY2039 (.inl ⟨g,s⟩) (dp1OrdLift2039 c))+
    dp1PolyX2039 (.inr g) i*dp1PolyY2039 (.inr g) (dp1OrdLift2039 c)

theorem dp1PolyMomentAux2039 (b : DP1B2039) (alpha : DP1Label2039→ℂ)
    (g : DP1Group2039) (i : DP1A2039) (c : DP1Color2039) :
    MvPolynomial.eval (dp1AuxPoint2039 b alpha) (dp1PolyMoment2039 g i c)=dp1AuxGroupMoment2039 b alpha g i c := by
  simp only [dp1PolyMoment2039,map_add,map_sum,map_mul,dp1PolyXAux2039,dp1PolyYAux2039,
    dp1AuxGroupMoment2039,dp1OrdLift2039]

#print axioms dp1PolyXAux2039
#print axioms dp1PolyYAux2039
#print axioms dp1PolyTailGroupSum2039
#print axioms dp1PolyYOrd2039
#print axioms dp1PolyAGroupZero2039
#print axioms dp1PolyMomentAux2039
end
end RectangularH3.FBOriginalV24
