import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Complex.Basic
namespace RectangularH3.Backwards107.YearEnd
open MvPolynomial Matrix LinearMap
noncomputable section
/-- One integral determinant including any auxiliary left multiplier:
the SAME integer coordinates work at every prime above one finite bound. -/
theorem u2_every_nonzero_integer_polynomial_has_a_single_integer_specialization_remaining_nonzero_modulo_all_primes_above_a_fixed_bound_dec27
 {X:Type*}(F:MvPolynomial X ℤ)(nonzero:F≠0) :
 ∃z:X→ℤ,∃bound:ℕ,∀p:ℕ,bound<p→
   MvPolynomial.eval₂Hom (Int.castRingHom (ZMod p)) (fun i=>(z i:ZMod p)) F≠0:=by
 classical
 have alive:∃z:X→ℤ,eval z F≠0:=by
  by_contra! h
  apply nonzero
  exact MvPolynomial.funext (fun z=>by simpa only [map_zero] using h z)
 obtain ⟨z,zh⟩:=alive
 refine ⟨z,(eval z F).natAbs,?_⟩
 intro p large zero
 have natp:0<(eval z F).natAbs:=Int.natAbs_pos.mpr zh
 have castzero:((eval z F:ℤ):ZMod p)=0:=by
  change (Int.castRingHom (ZMod p)) (eval z F)=0
  rw [MvPolynomial.eval₂_comp]
  exact zero
 have dvd:((p:ℕ):ℤ)∣eval z F:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castzero
 have ndiv:p∣(eval z F).natAbs:=by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd
 exact (Nat.not_le_of_lt large) (Nat.le_of_dvd natp ndiv)

/-- Uses an auxiliary integral matrix of indeterminates B. det(B*A) is
nonzero because the original A at the complex witness has a left inverse.
No actual inverse, nonzero pivot pattern, individual mark regularity, or
chosen bound on a suitable prime is assumed. Prescribe forbidden
coefficients equal to the zero polynomial before invoking this theorem. -/
theorem u2_every_single_original_integer_polynomial_matrix_stack_injective_at_one_complex_point_is_injective_at_one_common_integer_point_modulo_every_larger_prime_dec27
 {X I J:Type*}[Fintype I][Fintype J]
 (M:Matrix I J (MvPolynomial X ℤ))(c:X→ℂ)
 (ok:Function.Injective ((M.map (eval₂Hom (Int.castRingHom ℂ) c)).mulVec)):
 ∃z:X→ℤ,∃bound:ℕ,∀p:ℕ,p.Prime→bound<p→
   Function.Injective ((M.map (eval₂Hom (Int.castRingHom (ZMod p)) (fun i=>(z i:ZMod p)))).mulVec):=by
 classical
 let A:=M.map (eval₂Hom (Int.castRingHom ℂ) c)
 obtain ⟨back,left⟩:=A.mulVecLin.exists_leftInverse_of_injective (ker_eq_bot.mpr ok)
 let B:=LinearMap.toMatrix' back
 have prod:B*A=1:=by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_one]
  change (Matrix.toLin' (LinearMap.toMatrix' back)).comp A.mulVecLin=LinearMap.id
  rw [Matrix.toLin'_toMatrix',left]
 let Y:=X⊕(J×I)
 let U:Matrix J I (MvPolynomial Y ℤ):=fun j i=>MvPolynomial.X (.inr (j,i))
 let V:Matrix I J (MvPolynomial Y ℤ):=fun i j=>rename Sum.inl (M i j)
 let Q:=U*V
 let s:Y→ℂ:=Sum.elim c (fun ji=>B ji.1 ji.2)
 have ident {T:Type*}[CommRing T](z:Y→T):
  Q.map (eval₂Hom (Int.castRingHom T) z)=
  (Matrix.of fun j i=>z (.inr (j,i))) * M.map (eval₂Hom (Int.castRingHom T) (fun x=>z (.inl x))):=by
  dsimp only [Q]
  rw [Matrix.map_mul]
  congr 1
  · ext j i
    change eval₂Hom _ z (MvPolynomial.X (.inr (j,i)))=_
    simp
  · ext i j
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
 have one:Q.map (eval₂Hom (Int.castRingHom ℂ) s)=1:=(ident s).trans prod
 have nd:Q.det≠0:=by
  intro vanish
  have h:eval₂Hom (Int.castRingHom ℂ) s Q.det=0:=by rw [vanish,map_zero]
  rw [RingHom.map_det] at h
  change (Q.map (eval₂Hom (Int.castRingHom ℂ) s)).det=0 at h
  rw [one,Matrix.det_one] at h
  exact one_ne_zero h
 obtain ⟨w,N,persist⟩:=u2_every_nonzero_integer_polynomial_has_a_single_integer_specialization_remaining_nonzero_modulo_all_primes_above_a_fixed_bound_dec27 Q.det nd
 refine ⟨fun x=>w (.inl x),N,?_⟩
 intro p hp big
 letI:Fact p.Prime:=⟨hp⟩
 let z:Y→ZMod p:=fun i=>(w i:ZMod p)
 let A':=M.map (eval₂Hom (Int.castRingHom (ZMod p)) (fun x=>z (.inl x)))
 let B':Matrix J I (ZMod p):=fun j i=>z (.inr (j,i))
 have nz:(B'*A').det≠0:=by
  have h:=persist p big
  rw [RingHom.map_det] at h
  change (Q.map (eval₂Hom (Int.castRingHom (ZMod p)) z)).det≠0 at h
  rwa [ident] at h
 have inj:=Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
 intro x y eq
 apply inj
 change (B'*A')*ᵥx=(B'*A')*ᵥy
 rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
 exact congrArg (fun v=>B'*ᵥv) eq
end
end RectangularH3.Backwards107.YearEnd
