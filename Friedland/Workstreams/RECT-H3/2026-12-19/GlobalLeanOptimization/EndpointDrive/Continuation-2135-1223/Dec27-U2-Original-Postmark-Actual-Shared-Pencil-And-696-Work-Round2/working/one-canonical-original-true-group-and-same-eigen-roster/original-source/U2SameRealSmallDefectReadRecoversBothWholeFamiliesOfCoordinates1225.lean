import U2TrueSmallDAllMissingSecondMarksAndOriginalAnnSimultaneously1225
import U2OriginalSmallDPolynomialOwnerGraphAndItsActualPivot1225
namespace RectangularH3.Gale
open Matrix MvPolynomial LinearMap
open scoped BigOperators
noncomputable section
/-- A common read on literal R,Q, independent of the owner and all Gale
row choices. The target is exactly M2OwnerOut6592135 of the old rank proof. -/
def u2SameSmallFRead1358 {b H:ℕ}(c:(Fin b→ℂ)→ₗ[ℂ](Unit⊕Fin H→ℂ)):
    ((Fin b→ℂ)×(Fin b→ℂ))→ₗ[ℂ](M2OwnerOut6592135 b H→ℂ) where
  toFun z:=fun q=>q.elim (fun _=>c z.1 (.inl ())) (fun y=>y.elim (fun h=>c z.1 (.inr h)) z.2)
  map_add' a b:=by funext q;rcases q with ⟨⟩|h|j <;> simp
  map_smul' k a:=by funext q;rcases q with ⟨⟩|h|j <;> simp
/-- The same real supplementary radial marks put the true read into the
ORIGINAL pre-cut paper owner graph. If that read vanishes, BOTH real R
and Q vanish, as needed by the existing all-owner realization. -/
theorem u2_extra_physical_marks_supply_same_true_owner_graph1358
    {b H:ℕ}(ω:M2OwnerVars6592135 b H→ℂ)(v:Fin b→ℂ)
    (p:(Unit⊕Fin H)↪Fin b)(hp:IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix p _root_.id).det)):
    ∃(c:(Fin b→ℂ)→ₗ[ℂ](Unit⊕Fin H→ℂ))(ys:((Set.range p)ᶜ:Set (Fin b))→Fin b→ℂ),
      (∀j,∑t,ys j t=0) ∧ ∀i:Fin b,∀R Q:Fin b→ℂ,(∀j,∑t,ys j t*R t=0)→R i=0→
      (∀j,Q j=(ω (.inl j)-ω (.inl i))*(v i-v j)⁻¹*R j)→
      (∃x:Fin H→ℂ,∀t,u2SameSmallFRead1358 c (R,Q) t=∑h,x h*eval ω (m2PhysOwnerGen6592135 v i h t)) ∧
      (u2SameSmallFRead1358 c (R,Q)=0→R=0 ∧ Q=0):=by
  classical
  let M:=u2SmallActualFM1357.map (eval ω)
  obtain ⟨c,ys,_,all,unit⟩:=u2_exactly_b_minus_f_real_second_marks_for_same_F1355 M p hp
  have one:(fun _:Fin b=>(1:ℂ))∈LinearMap.range M.mulVecLin:=by
    refine ⟨Pi.single (.inl ()) 1,?_⟩
    funext j
    change (M*ᵥ_) j=1
    rw [show (M*ᵥ(Pi.single (.inl ()) 1)) j=_ from u2_same_alpha_matrix_reads_native_coefficients1357 ω _ j]
    simp
  refine ⟨c,ys,unit one,?_⟩
  intro i R Q extra own relation
  have r:=(all R).mp extra
  have coeff(j:Fin b):R j=c R (.inl ())+∑h:Fin H,c R (.inr h)*ω (.inr (j,h)):=by
    exact (congrFun r j).trans (u2_same_alpha_matrix_reads_native_coefficients1357 ω _ j)
  constructor
  · apply (m2_polynomial_owner_graph_iff6592135 v ω i _).mpr
    constructor
    · exact (coeff i).symm.trans own
    · intro j;exact (relation j).trans (congrArg ((ω (.inl j)-ω (.inl i))*(v i-v j)⁻¹*·) (coeff j))
  · intro zero
    have cr:c R=0:=by
      funext q;rcases q with ⟨⟩|h
      · exact congrFun zero (.inl ())
      · exact congrFun zero (.inr (.inl h))
    exact ⟨r.trans (by rw [cr,Matrix.mulVec_zero]),funext (fun j=>congrFun zero (.inr (.inr j)))⟩
#print axioms u2_extra_physical_marks_supply_same_true_owner_graph1358
end
end RectangularH3.Gale
namespace RectangularH3.Gale
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
/-- Use the SAME coefficient read c and the same supplementary labels
which are present in the actual Nodal.Ann, not a fresh F/annihilator
witness in each half of the argument. The unique coefficients of the
physical owner graph are precisely the nonconstant coordinates of cR. -/
theorem u2_same_original_read_supplies_every_small_d_matrix_column1417 {b H:ℕ}
    (v:Fin b→ℂ)(ω:M2OwnerVars6592135 b H→ℂ)(i:Fin b)
    (c:(Fin b→ℂ)→ₗ[ℂ](Unit⊕Fin H→ℂ))(R Q:Fin b→ℂ)
    (trueR:R=(u2SmallActualFM1357.map (eval ω))*ᵥ(c R))
    (own:R i=0)(qval:∀j,Q j=(ω (.inl j)-ω (.inl i))*(v i-v j)⁻¹*R j):
    let x:=fun h:Fin H=>c R (.inr h)
    (∀j,R j=∑h,(ω (.inr (j,h))-ω (.inr (i,h)))*x h) ∧
    (∀q,u2SameSmallFRead1358 c (R,Q) q=∑h,eval ω (m2PhysOwnerGen6592135 v i h q)*x h) ∧
    (x=0→R=0 ∧ Q=0) := by
  classical
  intro x
  have rc(j):R j=c R (.inl ())+∑h,x h*ω (.inr (j,h)) :=
    (congrFun trueR j).trans (u2_same_alpha_matrix_reads_native_coefficients1357 ω _ j)
  have base:c R (.inl ())=-(∑h,x h*ω (.inr (i,h))):=eq_neg_of_add_eq_zero_left ((rc i).symm.trans own)
  have rcomp(j):R j=∑h,(ω (.inr (j,h))-ω (.inr (i,h)))*x h:=by
    rw [rc j,base]
    simp_rw [sub_mul,mul_comm (ω _) (x _)]
    rw [Finset.sum_sub_distrib];abel
  refine ⟨rcomp,?_,?_⟩
  · have mem:∃coef:Fin H→ℂ,∀q,u2SameSmallFRead1358 c (R,Q) q=
          ∑h,coef h*eval ω (m2PhysOwnerGen6592135 v i h q):=by
      apply (m2_polynomial_owner_graph_iff6592135 v ω i _).mpr
      exact ⟨(rc i).symm.trans own,fun j=>(qval j).trans
        (congrArg ((ω (.inl j)-ω (.inl i))*(v i-v j)⁻¹*·) (rc j))⟩
    obtain ⟨coef,eq⟩:=mem
    have preserved:coef=x:=by
      funext h
      have hq:=eq (.inr (.inl h))
      change x h=_ at hq
      simpa [m2PhysOwnerGen6592135,apply_ite] using hq.symm
    intro q;simpa only [preserved,mul_comm] using eq q
  · intro zero
    have rr:R=0:=by funext j;simpa only [zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using rcomp j
    refine ⟨rr,?_⟩
    funext j;simpa only [rr,Pi.zero_apply,mul_zero] using qval j
#print axioms u2_same_original_read_supplies_every_small_d_matrix_column1417
end
end RectangularH3.Gale
