import FBActualOrbitChartMemV10_2039

/- Actual original numerical all-q record orbit from the literal common
   physical affine chart, using the already verified frame evaluation. -/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
noncomputable section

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
  let S:=fbActualOrbitSet2039 (a:=a) (b:=b) (R:=R) (B:=B) mark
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
    · change (C.den*C.guard).eval 0≠0
      rw [Polynomial.eval_mul]
      exact mul_ne_zero hd g0
    · rintro ⟨j,u⟩
      simp only [n,d,Polynomial.eval_mul,hnum]
      have hc:(C.F0*C.P1+C.G*C.P0) u j=s (j,u):=hslope j u
      rw [hc]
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
        field_simp [hPair.1,hPair.2]
      rw [eq]
      exact fbPhysicalChart_mem2039 mark e F t hPair.1 hPair.2
  obtain ⟨z,hz,test⟩:=dense q hq
  obtain ⟨X,Y,N,V,hRank,hInj,hKer,hL,hR,hS,eq⟩:=hz
  refine ⟨X,Y,N,V,hRank,hInj,hKer,hL,hR,hS,?_⟩
  rwa [eq] at test

#print axioms fbActualOrbit_of_physicalCharts2039
end
end RectangularH3.PaperPencil
