import U2RawGaleOnTheOriginalSupportedCoefficientAndMarkTableIsExactlyFullColumnRankOfOneExplicitStackOfIntegerPolynomialRowsOverEveryFieldDec27
import U2OneIntegralPolynomialStackOnAnyActualFloorSupportedCoordinatesRetainsFullColumnRankAtOneIntegerSpecializationAndAllSufficientlyLargePrimesFromOneComplexInjectivePointDec27OriginalProductR2
import M2EffectiveFloorBudget2135
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale MvPolynomial Matrix
noncomputable section
/-- Every allowed original table entry gets its own variable, every forbidden
entry stays the zero *polynomial*. The original coordinates of all r marks,
not just the selected columns of the native period, are variables too. -/
theorem u2_every_complex_supported_gale_witness_for_the_literal_original_floor_table_specializes_to_one_single_integer_tuple_and_every_sufficiently_large_prime_still_meets_all_original_rows_dec27
 {a b r k m p:ℕ}(e:Fin (k*m+p)↪Fin r)
 (G:Fin k→Fin (k*m+p)→ℂ)(x:Fin r→Fin a→ℂ)(y:Fin r→Fin b→ℂ)
 (supp:M2FloorSupport2135 k m p G)(full:RawFieldDirect2135 e G x y):
 ∃GG:Fin k→Fin (k*m+p)→ℤ,∃xx:Fin r→Fin a→ℤ,∃yy:Fin r→Fin b→ℤ,
 M2FloorSupport2135 k m p GG ∧ ∃N:ℕ,∀q:ℕ,q.Prime→N<q→
 RawFieldDirect2135 e (fun z i=>(GG z i:ZMod q)) (fun z u=>(xx z u:ZMod q)) (fun z j=>(yy z j:ZMod q)):=by
 classical
 let X:Type:=(Fin k×Fin (k*m+p))⊕(Fin r×Fin a)⊕(Fin r×Fin b)
 let D (z:Fin k)(i:Fin (k*m+p)):=i.val<z.val*m∨(k*m≤i.val ∧ i.val<k*m+p*z.val/k)
 let PG:Fin k→Fin (k*m+p)→MvPolynomial X ℤ:=fun z i=>if D z i then 0 else MvPolynomial.X (.inl (z,i))
 let PX:Fin r→Fin a→MvPolynomial X ℤ:=fun t u=>MvPolynomial.X (.inr (.inl (t,u)))
 let PY:Fin r→Fin b→MvPolynomial X ℤ:=fun t j=>MvPolynomial.X (.inr (.inr (t,j)))
 let current:X→ℂ:=Sum.elim (fun zi=>G zi.1 zi.2) (Sum.elim (fun tu=>x tu.1 tu.2) (fun tj=>y tj.1 tj.2))
 let A:=u2RawOriginalStackDec27 e PG PX PY
 have eqg:∀z i,eval₂Hom (Int.castRingHom ℂ) current (PG z i)=G z i:=by
  intro z i
  by_cases zero:D z i
  · have zz:G z i=0:=by rcases zero with h|h;exact (supp z i).1 h;exact (supp z i).2 h.1 h.2
    simp [PG,zero,zz]
  · simp [PG,zero,current]
 have eqc:A.map (eval₂Hom (Int.castRingHom ℂ) current)=u2RawOriginalStackDec27 e G x y:=by
  rw [show A=u2RawOriginalStackDec27 e PG PX PY from rfl,u2_evaluating_the_original_integer_polynomial_row_stack_is_the_literal_row_stack_on_the_evaluated_marks_and_table_dec27]
  simp [eqg,PX,PY,current]
 have inj:Function.Injective ((A.map (eval₂Hom (Int.castRingHom ℂ) current)).mulVec):=by
  rw [eqc]
  exact (u2_the_original_raw_gale_condition_over_any_field_is_identically_the_injectivity_of_all_four_polynomial_row_blocks_without_ever_choosing_any_mark_dependent_basis_dec27 e G x y).mp full
 obtain ⟨u,N,next⟩:=u2_every_single_original_integer_polynomial_matrix_stack_injective_at_one_complex_point_is_injective_at_one_common_integer_point_modulo_every_larger_prime_dec27 A current inj
 let gi:=fun z i=>eval u (PG z i)
 let xi:=fun t h=>eval u (PX t h)
 let yi:=fun t j=>eval u (PY t j)
 refine ⟨gi,xi,yi,?_,N,?_⟩
 · intro z i
   constructor
   · intro h;have hi:D z i:=Or.inl h;simp [gi,PG,hi]
   · intro l h;have hi:D z i:=Or.inr ⟨l,h⟩;simp [gi,PG,hi]
 · intro q hp big
   letI:Fact q.Prime:=⟨hp⟩
   let f:=eval₂Hom (Int.castRingHom (ZMod q)) (fun i=>(u i:ZMod q))
   have cast(P:MvPolynomial X ℤ):f P=(eval u P:ZMod q):=(MvPolynomial.eval₂_comp (Int.castRingHom (ZMod q)) u P).symm
   have use:=next q hp big
   change Function.Injective ((u2RawOriginalStackDec27 e PG PX PY).map f).mulVec at use
   rw [u2_evaluating_the_original_integer_polynomial_row_stack_is_the_literal_row_stack_on_the_evaluated_marks_and_table_dec27] at use
   apply (u2_the_original_raw_gale_condition_over_any_field_is_identically_the_injectivity_of_all_four_polynomial_row_blocks_without_ever_choosing_any_mark_dependent_basis_dec27 e _ _ _).mpr
   simpa only [cast,gi,xi,yi] using use

theorem u2_the_authentic_historical_onehundredthirtythree_gate_and_its_real_critical_grid_follow_from_one_same_complex_floor_supported_raw_gale_tuple_without_separately_supplying_any_prime_or_integral_polars_dec27
 {a b c k m p:ℕ}(st:Strict a b c)(kp:0<k)(cr:c≤expected a b c)
 (paid:k*expected a b c≤(k*m+p)*(expected a b c-c))
 (e:Fin (k*m+p)↪Fin (expected a b c))(G:Fin k→Fin (k*m+p)→ℂ)
 (x:Fin (expected a b c)→Fin a→ℂ)(y:Fin (expected a b c)→Fin b→ℂ)
 (supp:M2FloorSupport2135 k m p G)(full:RawFieldDirect2135 e G x y):
 effectiveFloorRawPeriodHit560185 a b c ∧ GridSpan a b c (expected a b c):=by
 obtain ⟨gg,xx,yy,floor,N,works⟩:=u2_every_complex_supported_gale_witness_for_the_literal_original_floor_table_specializes_to_one_single_integer_tuple_and_every_sufficiently_large_prime_still_meets_all_original_rows_dec27 e G x y supp full
 obtain ⟨q,gt,prime⟩:=Nat.exists_infinite_primes (N+1)
 have hit:effectiveFloorRawPeriodHit560185 a b c:=⟨k,m,p,q,kp,prime,cr,paid,e,gg,xx,yy,floor,works q prime gt⟩
 exact ⟨hit,valid_effective_floor_raw_period560185 st hit⟩
end
end RectangularH3.Backwards107.YearEnd
