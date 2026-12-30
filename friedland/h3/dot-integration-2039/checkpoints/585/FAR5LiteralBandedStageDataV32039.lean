import FAR5LiteralIndexCertificatesV32039
import FAR5PackedRectLiteralV52039
import FAR5BandedPackedStageReadV22039

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
noncomputable section

/-- The actual one-key original band transcript, no supplied rank.
The same packed product factors are used as the local row certificate
and its output; the stored prior/new labels index these very rows. -/
structure LiteralBandedStageData2039 where
  lo : Array Nat
  len : Array Nat
  original : Array (Array Nat)
  prior : Array (Array Nat)
  pivots : StagePivotIndexData2039
  coef : Array PackedRectLiteral2039
  defaultCoef : PackedRectLiteral2039

namespace LiteralBandedStageData2039
variable (D:LiteralBandedStageData2039) (T m n p:Nat)
def origCount (t:Fin T) : Nat := D.original[t.val]!.size
def priorCount (t:Fin T) : Nat := D.prior[t.val]!.size
def newCount (t:Fin T) : Nat := D.pivots.forward[t.val]!.size
def left (t:Fin T) : Nat := D.lo[t.val]!
def width (t:Fin T) : Nat := D.len[t.val]!
def productData (t:Fin T) : PackedRectLiteral2039 := D.coef.getD t.val D.defaultCoef

/-- All bounds are literal Nat checks. No matrix elimination, no
global pairwise search, and each prior row uses its true inverse label. -/
structure Valid : Prop where
  bound : ∀t:Fin T,D.left T t+D.width T t≤n
  pivotIndex : D.pivots.valid T n (D.newCount T)
  originalBound : ∀t:Fin T,∀j:Fin (D.origCount T t),(D.original[t.val]!)[j.val]!<m
  priorBound : ∀t:Fin T,∀j:Fin (D.priorCount T t),(D.prior[t.val]!)[j.val]!<n
  priorStage : ∀t:Fin T,∀j:Fin (D.priorCount T t),
    D.pivots.inverseStage[(D.prior[t.val]!)[j.val]!]!<t.val
  priorLower : ∀t:Fin T,∀j:Fin (D.priorCount T t),
    D.left T t≤(D.prior[t.val]!)[j.val]!
  priorUpper : ∀t:Fin T,∀j:Fin (D.priorCount T t),
    let s:=D.pivots.inverseStage[(D.prior[t.val]!)[j.val]!]!
    D.lo[s]!+D.len[s]!≤D.left T t+D.width T t
  pivotInWindow : ∀t:Fin T,∀j:Fin (D.newCount T t),
    D.left T t≤D.pivots.f T (D.newCount T) t j ∧
      D.pivots.f T (D.newCount T) t j<D.left T t+D.width T t
  diagonal : ∀t:Fin T,∀j:Fin (D.newCount T t),
    ((D.productData T t).rem[j.val]! / p^(D.pivots.f T (D.newCount T) t j-D.left T t))%p=1
  zeroLeft : ∀t:Fin T,∀j:Fin (D.newCount T t),∀v:Fin (D.width T t),
    D.left T t+v.val<D.pivots.f T (D.newCount T) t j→
      ((D.productData T t).rem[j.val]! / p^v.val)%p=0

variable [Fact (Nat.Prime p)]
/-- Exact true global-pivot certificate constructed using these same
literal row coefficients and the exact inverse-label certificate.
The actual stage product is still to be supplied by a checked
PackedRectLiteral.sound with physical factor reads. -/
def stageData (h:D.Valid T m n p) : BandedStageData (K:=ZMod p) (m:=m) (n:=n) (T:=T) where
  lo:=D.left T
  len:=D.width T
  origCount:=D.origCount T
  priorCount:=D.priorCount T
  newCount:=D.newCount T
  bound:=h.bound
  pivots:=D.pivots.equiv T n (D.newCount T) h.pivotIndex
  original:=fun t i=>⟨(D.original[t.val]!)[i.val]!,h.originalBound t i⟩
  prior:=fun t i=>⟨(D.prior[t.val]!)[i.val]!,h.priorBound t i⟩
  priorStage:=h.priorStage
  priorLower:=h.priorLower
  priorUpper:=h.priorUpper
  localU:=fun t=>(D.productData T t).result (D.newCount T t) (D.width T t) p
  coef:=fun t=>Matrix.submatrix ((D.productData T t).L (D.newCount T t) (D.origCount T t+D.priorCount T t) p) id finSumFinEquiv
  pivotInWindow:=h.pivotInWindow
  diagonal:=by
    intro t j
    change ((((D.productData T t).rem[j.val]! /
      p^(D.pivots.f T (D.newCount T) t j-D.left T t))%p : Nat):ZMod p)=1
    simpa only [Nat.cast_one] using congrArg (fun z:Nat=>(z:ZMod p)) (h.diagonal t j)
  zeroLeft:=by
    intro t j v hv
    change ((((D.productData T t).rem[j.val]! / p^v.val)%p : Nat):ZMod p)=0
    simpa only [Nat.cast_zero] using congrArg (fun z:Nat=>(z:ZMod p)) (h.zeroLeft t j v hv)

theorem packedCoef_read (h:D.Valid T m n p) (t:Fin T) :
    (D.stageData T m n p h).packedCoef t =
      (D.productData T t).L (D.newCount T t) (D.origCount T t+D.priorCount T t) p := by
  ext i j
  let M : Matrix (Fin (D.newCount T t)) (Fin (D.origCount T t+D.priorCount T t)) (ZMod p) :=
    (D.productData T t).L (D.newCount T t) (D.origCount T t+D.priorCount T t) p
  let e : Fin (D.origCount T t)⊕Fin (D.priorCount T t)≃Fin (D.origCount T t+D.priorCount T t) :=
    finSumFinEquiv
  change M i (e (e.symm j))=M i j
  exact congrArg (fun z=>M i z) (e.apply_symm_apply j)

#print axioms stageData
#print axioms packedCoef_read
end LiteralBandedStageData2039
end
end FACombo.R5
