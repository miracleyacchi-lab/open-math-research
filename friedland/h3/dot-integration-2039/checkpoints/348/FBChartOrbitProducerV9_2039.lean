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
      exact Equiv.sum_comp e _
    rw [hprod]
    exact (record j u).symm

/-- Actual all-q numerical orbit, provided the local physical interpolation
    produces every slope at ONE common base record.  No arbitrary raw arm
    or independent fake quotient appears in the conclusion. -/
theorem fbActualOrbit_of_physicalCharts2039 {a b r:Nat} {K R B:Type}
    (mark:K↪Fin r) (e:Fin a×Fin b≃Fin r⊕Fin (a*b-r))
    (base:HighRealRows2227 K R B×Fin (a*b-r)→ℂ)
    (frames:∀ s:HighRealRows2227 K R B×Fin (a*b-r)→ℂ,
      ∃ F:FBPhysicalOrbitChart2039 mark e,
      F.C.M0.det≠0 ∧ F.C.guard.eval 0≠0 ∧
      (∀ j u,(F.C.F0*F.C.P0) u j=base (j,u)) ∧
      (∀ j u,(F.C.F0*F.C.P1+F.C.G*F.C.P0) u j=s (j,u))) :
    QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) mark := by
  classical
  intro q hq
  let S:=fbActualOrbitSet2039 (R:=R) (B:=B) mark
  have dense:∀ q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→∃z∈S,MvPolynomial.eval z q≠0 := by
    apply rational_curves_dense S base
    intro s
    obtain ⟨F,m0,g0,hbase,hslope⟩:=frames s
    let C:=F.C
    obtain ⟨num,hd,hnum,he⟩:=rational_frame_curve_coefficients C.M0 C.M1 C.M2 C.F0 C.G C.P0 C.P1 C.P2 m0
    change C.den.eval 0≠0 at hd
    change ∀ u j,(num (u,j)).eval 0=C.den.eval 0*(C.F0*C.P1+C.G*C.P0) u j at hnum
    change ∀ t:ℂ,C.den.eval t≠0→∀ u j,(C.numerator u j).eval t/C.den.eval t=(C.F0*C.P0) u j+t*(num (u,j)).eval t/C.den.eval t at he
    let d:=C.den*C.guard
    let n : HighRealRows2227 K R B×Fin (a*b-r)→Polynomial ℂ:=fun ju=>num (ju.2,ju.1)*C.guard
    refine ⟨d,n,?_,?_,?_⟩
    · exact mul_ne_zero hd g0
    · rintro ⟨j,u⟩
      simp only [n,d,Polynomial.eval_mul,hnum,hslope]
      ring
    · intro t hdt
      have hPair:C.den.eval t≠0 ∧ C.guard.eval t≠0:=by
        simpa only [d,Polynomial.eval_mul,mul_ne_zero_iff] using hdt
      have eq:(fun ju=>base ju+t*(n ju).eval t/d.eval t)=
        fun ju=>(C.numerator ju.2 ju.1).eval t/C.den.eval t := by
        funext ju
        rcases ju with ⟨j,u⟩
        rw [he t hPair.1 u j,hbase]
        simp only [d,n,Polynomial.eval_mul]
        field_simp [hPair.1,hPair.2] <;> ring
      rw [eq]
      exact fbPhysicalChart_mem2039 mark e F t hPair.1 hPair.2
  obtain ⟨z,hz,test⟩:=dense q hq
  obtain ⟨X,Y,N,V,hRank,hInj,hKer,hL,hR,hS,eq⟩:=hz
  refine ⟨X,Y,N,V,hRank,hInj,hKer,hL,hR,hS,?_⟩
  rwa [eq] at test

#print axioms fb_radial_rank_of_surj2039
#print axioms fbPhysicalChart_mem2039
#print axioms fbActualOrbit_of_physicalCharts2039
end
end RectangularH3.PaperPencil
