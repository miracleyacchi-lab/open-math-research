import FourTwoPlaneSlice1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The physical H-plane conormal, read on C=span(z_H)⊕C', is zero if
its same literal free-quotient test is injective. Every lift uses the
actual pair span=ker P, and the original ordinary/divided-difference
source vector z_i; the quotient coefficient X is chosen only once. -/
theorem two_plane_quotient_consume1405 {b n l k m:ℕ} {D:Type*} [Fintype D]
    (P:Matrix (Fin k) (Fin 2×Fin b) ℂ)
    (t:Fin n→ℂ) (y:Fin n→Fin b→ℂ)
    (hP:Function.Surjective P.mulVec)
    (hKer:LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker P.mulVecLin)
    (F:Matrix (Fin (n+l)) (Fin 2×Fin b) ℂ)
    (hLead:∀i:Fin n,F (Fin.castAdd l i)=0)
    (hPair:∀i:Fin (n+l),∀j:Fin n,dotProduct (F i) (fun r=>pairMatrix1302 t y r j)=0)
    (z:Fin m→Fin (n+l)→ℂ) (ζ:Fin m→Fin l→ℂ)
    (hz:∀i x,z i (Fin.natAdd n x)=ζ i x)
    (V:D×Fin m→Fin 2×Fin b→ℂ)
    (hT:∀ row:D×Fin m,(∑ i:Fin (n+l),dotProduct (F i) (V row)*z row.2 i)=0)
    (hRank:Function.Injective (Matrix.of (fun (row:D×Fin m) (rx:Fin k×Fin l)=>
        (P.mulVec (V row)) rx.1*ζ row.2 rx.2)).mulVec) : F=0 := by
  classical
  choose X hX using fun x:Fin l=>pair_annihilator_factors1405 P t y hP hKer
    (F (Fin.natAdd n x)) (hPair _)
  let U:Fin k×Fin l→ℂ:=fun rx=>X rx.2 rx.1
  let M:Matrix (D×Fin m) (Fin k×Fin l) ℂ:=Matrix.of (fun row rx=>(P.mulVec (V row)) rx.1*ζ row.2 rx.2)
  have hMU:M.mulVec U=0 := by
    funext row
    have hh:=hT row
    rw [Fin.sum_univ_add] at hh
    simp only [hLead,zero_dotProduct,zero_mul,Finset.sum_const_zero,zero_add,hX,hz] at hh
    calc
      M.mulVec U row = ∑ x:Fin l,dotProduct (X x) (P.mulVec (V row))*ζ row.2 x := by
        simp only [M,U,Matrix.mulVec,dotProduct,Matrix.of_apply,Fintype.sum_prod_type,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro r _
        simp only [← Finset.sum_mul]
        ring
      _=0:=hh
  have hU:U=0:=hRank (hMU.trans (Matrix.mulVec_zero M).symm)
  have hTail (x:Fin l) : F (Fin.natAdd n x)=0 := by
    funext p
    have hh:=hX x (Pi.single p 1)
    have hxx:X x=0 := by
      funext r
      exact congrFun hU (r,x)
    rw [hxx,zero_dotProduct] at hh
    simpa [dotProduct,Pi.single_apply,mul_ite] using hh
  ext i p
  exact Fin.addCases (motive:=fun i => F i p=0) (fun g=>congrFun (hLead g) p) (fun h=>congrFun (hTail h) p) i

#print axioms two_plane_quotient_consume1405
end
end RectangularH3.Four.V24
