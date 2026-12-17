import ProjectiveActualStackWitness141

/-! Promote any polynomially open witness on actual marks to a global
maximal-rank marked configuration, with zero conormal. In particular
coordinate radial/augmented rank witnesses need not themselves have
maximal Jacobian rank. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

private theorem exists_nonzero_eval_marks141 (p : K[X]) (h : p≠0) :
    ∃ t : K, p.eval t≠0 := by
  by_contra! hn
  have he : {t : K | p.IsRoot t}=Set.univ := Set.eq_univ_of_forall hn
  apply h
  exact Polynomial.eq_zero_of_infinite_isRoot p (by rw [he]; exact Set.infinite_univ)

theorem actual_rank_d_promote_marks_open141
    (d : ℕ) (hRank : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (b : MarkedState141 K I A B C) (hb : b.good d)
    (P : MarkedState141 K I A B C → Prop) (hP : PolyOpenTest141 P)
    (s : MarkedState141 K I A B C) (hs : P {s with f:=0}) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ P a := by
  let L := baseStateLine141 b s 0
  have h1 : L.at 1={s with f:=0} := by
    cases s
    simp [L,baseStateLine141,MarkedState141.at,affineCoordinate140,Pi.sub_apply,atParam]
  have h0 : L.at 0={b with f:=0} := by
    cases b
    simp [L,baseStateLine141,MarkedState141.at,affineCoordinate140,atParam]
  obtain ⟨p,hp,hP'⟩ := hP L 1 (by rwa [h1])
  have hR0 : atParam (jacPolynomialState141 L) 0 = b.jac := by
    rw [jacPolynomialState_at141,h0]
    rfl
  obtain ⟨q,hq,hR'⟩ := polynomial_arc_rank_at_point141 (jacPolynomialState141 L) 0
  have nz {t : K} {p : K[X]} (h : p.eval t≠0) : p≠0 := by
    intro h₀
    simp [h₀] at h
  obtain ⟨t,ht⟩ := exists_nonzero_eval_marks141 (p*q) (mul_ne_zero (nz hp) (nz hq))
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
  refine ⟨L.at t,⟨?_,?_⟩,hP' t ht.1⟩
  · apply (hRank _).antisymm
    have hh := hR' t ht.2
    rwa [hR0,hb.1,jacPolynomialState_at141] at hh
  · have hzero : (L.at t).f=0 := by
      ext i j
      exact Polynomial.eval_zero
    rw [hzero,Matrix.mul_zero]

#print axioms actual_rank_d_promote_marks_open141
end
end RectangularH3.Projective
