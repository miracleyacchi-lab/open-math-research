import FourPencilGeneric1302
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- V24 §6.7, own-side slice. Here A is the *actual* bilinear
coefficient array of the conormal along z_i. Distinct slopes and the
original y-span suffice; no independent z_i rank assumption is used. -/
theorem two_plane_own_slice_zero1405 {b n:ℕ}
    (t:Fin n→ℂ) (ht:Function.Injective t) (y:Fin n→Fin b→ℂ)
    (hY:Function.Surjective (Matrix.of (fun v j=>y j v)).mulVec)
    (i:Fin n) (A:Fin 2×Fin b→ℂ)
    (hA:(∑ v,A (1,v)*y i v)=0)
    (hB:∀v,A (0,v)+t i*A (1,v)=0)
    (hC:∀j,(∑ v,(A (0,v)+t j*A (1,v))*y j v)=0) : A=0 := by
  have hrow (j:Fin n) : ∑v,A (1,v)*y j v=0 := by
    by_cases hji:j=i
    · simpa [hji] using hA
    · have hdiff (v:Fin b) : A (0,v)+t j*A (1,v)=(t j-t i)*A (1,v) := by
        linear_combination hB v
      have hh:=hC j
      simp_rw [hdiff] at hh
      simp only [mul_assoc,←Finset.mul_sum] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (ht.ne hji))
  let Y : Matrix (Fin b) (Fin n) ℂ := Matrix.of (fun v j=>y j v)
  let a:Fin b→ℂ := fun v=>A (1,v)
  have hK : a ᵥ* Y=0 := by
    funext j
    exact hrow j
  have ha : a=0 := by
    funext v
    obtain ⟨w,hw⟩:=hY (Pi.single v 1)
    have hh : dotProduct a (Pi.single v 1)=0 := by
      change Y.mulVec w=Pi.single v 1 at hw
      rw [←hw,dotProduct_mulVec,hK,zero_dotProduct]
    simpa [dotProduct,Pi.single_apply, mul_ite] using hh
  funext ⟨u,v⟩
  have h1 : A (1,v)=0 := congrFun ha v
  fin_cases u
  · have hh := hB v
    rw [h1,mul_zero,add_zero] at hh
    exact hh
  · exact h1

/-- Actual factorization of the conormal through its prescribed quotient P.
The range=ker property is the accepted pencil-frame statement, and the
same algebraic quotient coordinates (not a second free representative)
are used for every contraction z. -/
theorem pair_annihilator_factors1405 {b k n:ℕ}
    (P:Matrix (Fin k) (Fin 2×Fin b) ℂ)
    (t:Fin n→ℂ) (y:Fin n→Fin b→ℂ)
    (hP:Function.Surjective P.mulVec)
    (hK:LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker P.mulVecLin)
    (a:Fin 2×Fin b→ℂ)
    (hzero:∀j,dotProduct a (fun w=>pairMatrix1302 t y w j)=0) :
    ∃ x:Fin k→ℂ, ∀ z:Fin 2×Fin b→ℂ,
      dotProduct a z=dotProduct x (P.mulVec z) := by
  classical
  obtain ⟨R,hR⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp hP
  let M:=pairMatrix1302 t y
  have haM : a ᵥ* M=0 := by funext j;exact hzero j
  refine ⟨a ᵥ* R,?_⟩
  intro z
  have hPz : z-R.mulVec (P.mulVec z)∈LinearMap.ker P.mulVecLin := by
    change P.mulVecLin (z-R.mulVec (P.mulVec z))=0
    rw [map_sub]
    change P.mulVec z-P.mulVec (R.mulVec (P.mulVec z))=0
    rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec,sub_self]
  rw [←hK] at hPz
  obtain ⟨w,hw⟩:=hPz
  change M.mulVec w=z-R.mulVec (P.mulVec z) at hw
  have h0 : dotProduct a (z-R.mulVec (P.mulVec z))=0 := by
    rw [←hw,dotProduct_mulVec,haM,zero_dotProduct]
  rw [dotProduct_sub,dotProduct_mulVec] at h0
  exact sub_eq_zero.mp h0

#print axioms two_plane_own_slice_zero1405
#print axioms pair_annihilator_factors1405
end
end RectangularH3.Four.V24
