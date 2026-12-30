import QROriginalNumericalCoreV6_2039
import FBPolynomialFrameBasisV4
import FBActualFrameChartDefsOnlyV5_2039
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- The actual frame curves yield the original numerical all-q orbit.  This
   is a source-only exact bridge: the literal selected physical local maps
   must still supply the full slope equations, and each curve's radial and
   arm representatives must satisfy the physical readings stated below. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
noncomputable section

/-- Full row rank follows from the genuine surjective radial evaluation,
    by its actual right inverse and the rank inequality. -/
theorem fb_radial_rank_of_surj2039 {a b r:Nat}
    (Rad:Matrix (Fin r) (Fin a×Fin b) ℂ) (sur:Function.Surjective Rad.mulVec) :
    Rad.rank=r := by
  obtain ⟨L,hL⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp sur
  have h:=Matrix.rank_mul_le_left Rad L
  rw [hL,Matrix.rank_one,Fintype.card_fin] at h
  exact le_antisymm (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height Rad) h

/-- A true coordinate frame chart, read in the original factor axes.
    The polynomial quotient numerator is not given as a free parameter:
    H and M are the same actual frame polynomials from ActualFrameChart.
    Literal radial/product and private arm readings are required for EVERY
    parameter, not only to first order. -/
structure FBPhysicalOrbitChart2039 {a b r:Nat} {K R B:Type}
    (mark:K↪Fin r) (e:Fin a×Fin b≃Fin r⊕Fin (a*b-r)) where
  C : ActualFrameChart ℂ (Fin (a*b-r)) (Fin r⊕Fin (a*b-r)) (HighRealRows2227 K R B)
  X : ℂ→Fin r→Fin a→ℂ
  Y : ℂ→Fin r→Fin b→ℂ
  zeroRad : ∀ u j,C.H u (.inl j)=0
  guardExact : C.guard=(C.H.submatrix id Sum.inr).det
  radialRead : ∀ t,
    (((C.M.map (Polynomial.evalRingHom t)).transpose.submatrix Sum.inl id).submatrix id e)
      = SharedSpine.highRadial2135 (X t) (Y t)
  privateL : ∀ (t:ℂ) (i:K) (j:B),∃ dx:Fin a→ℂ,∃ dy:Fin b→ℂ,
    ∀ u:Fin a×Fin b,(C.P.map (Polynomial.evalRingHom t)) (e u) (.inl (i,j))=
      X t (mark i) u.1*dy u.2+dx u.1*Y t (mark i) u.2
  privateR : ∀ (t:ℂ) (j:R) (i:K),∃ dx:Fin a→ℂ,∃ dy:Fin b→ℂ,
    ∀ u:Fin a×Fin b,(C.P.map (Polynomial.evalRingHom t)) (e u) (.inr (.inl (j,i)))=
      X t (mark i) u.1*dy u.2+dx u.1*Y t (mark i) u.2
  shared : ∀ (t:ℂ) (ij:HighOff2227 K) (u:Fin a×Fin b),
    (C.P.map (Polynomial.evalRingHom t)) (e u) (.inr (.inr ij))=
      X t (mark ij.val.1) u.1*Y t (mark ij.val.2) u.2

/-- The genuine original broad numerical record space, with factor and
    basis variables existentially retained. Record coordinates are indexed
    (actual row, quotient coordinate), exactly as QRActualOrbitRecords. -/
def fbActualOrbitSet2039 {a b r:Nat} {K R B:Type} (mark:K↪Fin r) :
    Set (HighRealRows2227 K R B×Fin (a*b-r)→ℂ) :=
  {z | ∃ (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
    (V:Matrix (HighRealRows2227 K R B) (Fin a×Fin b) ℂ),
    (SharedSpine.highRadial2135 X Y).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin=LinearMap.ker (SharedSpine.highRadial2135 X Y).mulVecLin ∧
    (∀ (i:K) (j:B),∃ dx:Fin a→ℂ,∃ dy:Fin b→ℂ,∀ u:Fin a×Fin b,
       V (.inl (i,j)) u=X (mark i) u.1*dy u.2+dx u.1*Y (mark i) u.2) ∧
    (∀ (j:R) (i:K),∃ dx:Fin a→ℂ,∃ dy:Fin b→ℂ,∀ u:Fin a×Fin b,
       V (.inr (.inl (j,i))) u=X (mark i) u.1*dy u.2+dx u.1*Y (mark i) u.2) ∧
    (∀ (ij:HighOff2227 K) (u:Fin a×Fin b),
       V (.inr (.inr ij)) u=X (mark ij.val.1) u.1*Y (mark ij.val.2) u.2) ∧
    z=(fun ju=>(V*N) ju.1 ju.2)}

/-- At every guarded chart value the actual numerical record belongs to
    that original space. The proof constructs the annihilator basis using
    the actual frame, then reindexes the SAME ambient coordinates. -/
theorem fbPhysicalChart_mem2039 {a b r:Nat} {K R B:Type} (mark:K↪Fin r)
    (e:Fin a×Fin b≃Fin r⊕Fin (a*b-r)) (F:FBPhysicalOrbitChart2039 mark e)
    (t:ℂ) (den:F.C.den.eval t≠0) (guard:F.C.guard.eval t≠0) :
    (fun ju=>(F.C.numerator ju.2 ju.1).eval t/F.C.den.eval t)∈fbActualOrbitSet2039 (R:=R) (B:=B) mark := by
  classical
  have hg:(F.C.H.submatrix id Sum.inr).det.eval t≠0 := by rw [←F.guardExact]; exact guard
  obtain ⟨N,sur,inj,ker,record⟩:=actual_polynomial_frame_basis F.C.M F.C.H F.C.P F.zeroRad t den hg
  let Rad:Matrix (Fin r) (Fin r⊕Fin (a*b-r)) ℂ :=
    (F.C.M.map (Polynomial.evalRingHom t)).transpose.submatrix Sum.inl id
  let V0 := (F.C.P.map (Polynomial.evalRingHom t)).transpose
  let V := V0.submatrix id e
  let N' := N.submatrix e id
  have h:=frame_basis_reindex e Rad N sur inj ker
  change Function.Surjective (Rad.submatrix id e).mulVec ∧ Function.Injective N'.mulVec ∧
    LinearMap.range N'.mulVecLin=LinearMap.ker (Rad.submatrix id e).mulVecLin at h
  have read:Rad.submatrix id e=SharedSpine.highRadial2135 (F.X t) (F.Y t) := F.radialRead t
  rw [read] at h
  refine ⟨F.X t,F.Y t,N',V,fb_radial_rank_of_surj2039 _ h.1,h.2.1,h.2.2,?_,?_,?_,?_⟩
  · intro i j
    exact F.privateL t i j
  · intro j i
    exact F.privateR t j i
  · exact F.shared t
  · funext ju
    rcases ju with ⟨j,u⟩
    have hprod:(V*N') j u=(V0*N) j u := by
      change (∑ x:Fin a×Fin b,V0 j (e x)*N (e x) u)=_
      exact Equiv.sum_comp e (fun x:Fin r⊕Fin (a*b-r)=>V0 j x*N x u)
    rw [hprod]
    exact (record j u).symm

#print axioms fb_radial_rank_of_surj2039
#print axioms fbPhysicalChart_mem2039
end
end RectangularH3.PaperPencil
