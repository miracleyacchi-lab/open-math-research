import FBPivotKernel
import FBProjectedRankOne
import FBAugmentLift
import FBIntegerAugmentation
import Mathlib.Data.Complex.Basic

/- A single soundness theorem for every fixed old QR local certificate.
   The original integral A,B and rank-one correction factors are inputs;
   finite-field pivots and inverse arrays are only algebraic evidence.
   No old numeric rank integer is trusted. The exact raw physical factor
   read into A,B,v,w is still a separate mandatory obligation. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {N U P D H W G:Type*}
variable [Fintype N] [Fintype U] [Fintype P] [Fintype D] [Fintype H] [Fintype W] [Fintype G]
variable [DecidableEq N] [DecidableEq D] [DecidableEq U] [DecidableEq P] [DecidableEq W] [DecidableEq G] [DecidableEq H]

private abbrev QF2039 := ZMod 1009
private instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩

/-- Literal row-and-complement coordinates, annihilator checks and
    selected projected square inverse. These conditions can be checked
    with the previously accepted packed radix product helpers. -/
structure QRProjectedCertificate2039
    (A:Matrix N U ℤ) (B:Matrix P D ℤ) (v:H→N→ℤ) (w:H→D→ℤ) where
  J : Matrix W N QF2039
  F : Matrix G D QF2039
  pA : U ↪ N
  fA : W ↪ N
  pB : P ↪ D
  fB : G ↪ D
  coverA : ∀n:N,(∃u,pA u=n)∨∃j,fA j=n
  coverB : ∀d:D,(∃p,pB p=d)∨∃j,fB j=d
  annA : J * A.map (Int.castRingHom QF2039)=0
  annB : F * (B.map (Int.castRingHom QF2039)).transpose=0
  idA : ∀i j:W,J i (fA j)=if i=j then 1 else 0
  idB : ∀i j:G,F i (fB j)=if i=j then 1 else 0
  invA : Matrix U U QF2039
  invB : Matrix P P QF2039
  pivA : (A.map (Int.castRingHom QF2039)).submatrix pA id * invA=1
  pivB : ((B.map (Int.castRingHom QF2039)).transpose).submatrix pB id * invB=1
  flatten : W×G≃H
  Cproj : Matrix H H QF2039
  Cinv : Matrix H H QF2039
  entries : ∀i j,Cproj i j=
    J.mulVec (fun n=>(v i n:QF2039)) (flatten.symm j).1 *
    F.mulVec (fun d=>(w i d:QF2039)) (flatten.symm j).2
  cinv : Cproj*Cinv=1

omit [Fintype W] in
theorem qrProjectedCertificateSound2039
    (A:Matrix N U ℤ) (B:Matrix P D ℤ) (v:H→N→ℤ) (w:H→D→ℤ)
    (proof:QRProjectedCertificate2039 (W:=W) (G:=G) A B v w):
    ∀T:Matrix N D ℂ,∃X:Matrix U D ℂ,∃Y:Matrix N P ℂ,∃l:H→ℂ,
      A.map (Int.castRingHom ℂ)*X+Y*B.map (Int.castRingHom ℂ)+
      (∑h,l h • (outer (v h) (w h)).map (Int.castRingHom ℂ))=T := by
  classical
  let Am:=A.map (Int.castRingHom QF2039)
  let Bm:=B.map (Int.castRingHom QF2039)
  let vm (h:H) (n:N):QF2039:=v h n
  let wm (h:H) (d:D):QF2039:=w h d
  have surA:Function.Surjective (Am.submatrix proof.pA id).mulVec:=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨proof.invA,proof.pivA⟩
  have surB:Function.Surjective (Bm.transpose.submatrix proof.pB id).mulVec:=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨proof.invB,proof.pivB⟩
  have kA:=kernel_of_literal_pivots Am proof.J proof.pA proof.fA proof.coverA proof.annA proof.idA surA
  have kB:=kernel_of_literal_pivots Bm.transpose proof.F proof.pB proof.fB proof.coverB proof.annB proof.idB surB
  have surF:=onto_of_literal_free proof.F proof.fB proof.idB
  have projected:=selected_outer_onto proof.J proof.F vm wm proof.flatten proof.Cproj proof.Cinv proof.entries proof.cinv
  have hmod:=augmented_surjective Am Bm proof.J proof.F (fun h=>outer (vm h) (wm h)) kA kB surF projected
  apply augmentFormula_lift_int (p:=1009) A B (fun h=>outer (v h) (w h))
  intro T
  obtain ⟨X,Y,l,h⟩:=hmod T
  refine ⟨X,Y,l,?_⟩
  have eq (i:H):(outer (v i) (w i)).map (Int.castRingHom QF2039)=outer (vm i) (wm i):=by
    ext n d
    simp [outer,vm,wm]
  simpa only [eq,Am,Bm] using h

#print axioms qrProjectedCertificateSound2039
end RectangularH3.FBOriginalV24
