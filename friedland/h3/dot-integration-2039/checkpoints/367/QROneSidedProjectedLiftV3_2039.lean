import FBAugmentMatrix

/- General one-sided projected interpolation lift. Useful also for
   the true SAME-block grouped witnesses whose source free matrix need
   not literally be [I;-Q]. Only the actual J annihilator kernel and
   ontoJ, plus the TRUE projected correction/radial offer, are assumed.
   No arbitrary separate target quotient is needed. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N U G P D H:Type*} [Field K]
variable [Fintype N] [Fintype U] [Fintype P] [Fintype D] [Fintype H]
variable [DecidableEq N] [DecidableEq D]

theorem qrOneSidedProjectedLift2039
    (A:Matrix N U K) (B:Matrix P D K) (J:Matrix G N K)
    (C:H→Matrix N D K)
    (kerJ:∀x:N→K,J.mulVec x=0→∃z:U→K,A.mulVec z=x)
    (ontoJ:Function.Surjective J.mulVec)
    (projected:∀S:Matrix G D K,∃Y:Matrix G P K,∃l:H→K,
      Y*B+J*(∑h,l h • C h)=S):
    Function.Surjective (augmentMatrix A B C).mulVec := by
  classical
  apply augmentMatrix_surjective
  intro T
  obtain ⟨Y,l,hy⟩:=projected (J*T)
  choose v hv using fun p:P=>ontoJ (fun g=>Y g p)
  let Y0:Matrix N P K:=fun n p=>v p n
  have hY:J*Y0=Y:=by
    ext g p
    exact congrFun (hv p) g
  let S:Matrix N D K:=∑h,l h • C h
  let W:Matrix N D K:=T-Y0*B-S
  have hW:J*W=0:=by
    change Y*B+J*S=J*T at hy
    change J*(T-Y0*B-S)=0
    rw [Matrix.mul_sub,Matrix.mul_sub,←Matrix.mul_assoc,hY,←hy]
    abel
  have colzero (d:D):J.mulVec (fun n=>W n d)=0:=by
    funext g
    exact congrFun (congrFun hW g) d
  choose z hz using fun d:D=>kerJ _ (colzero d)
  let X:Matrix U D K:=fun u d=>z d u
  have hX:A*X=W:=by
    ext n d
    exact congrFun (hz d) n
  refine ⟨X,Y0,l,?_⟩
  change A*X+Y0*B+S=T
  rw [hX]
  dsimp only [W]
  abel

#print axioms qrOneSidedProjectedLift2039
end RectangularH3.FBOriginalV24
