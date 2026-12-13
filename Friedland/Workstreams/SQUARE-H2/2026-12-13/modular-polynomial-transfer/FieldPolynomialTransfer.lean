import ResearchVerification.Friedland.BoundedGrid

/-! Final characteristic transfer for the actual integer-polynomial
tangent family. No rational lifting of individual modular pivots or
kernel bases. The auxiliary right-inverse variables are only used to
obtain a complex witness; the existing quadratic-grid theorem
supplies the original, smaller factor grid. Staged Lean candidate. -/

namespace ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer

open Matrix MvPolynomial
open scoped BigOperators

section Specialization
variable {F : Type} [Field F]

theorem injectivity_polynomial {I U P : Type} [Fintype I] [Fintype U]
    (M : Matrix I U (MvPolynomial P F)) (x₀ : P → F)
    (h₀ : Function.Injective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial P F, Q ≠ 0 ∧ ∀ x : P → F,
      eval x Q ≠ 0 → Function.Injective (M.map (eval x)).mulVec := by
  classical
  let A := M.map (eval x₀)
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  let D := B.map (MvPolynomial.C : F →+* MvPolynomial P F)*M
  have hEval (x : P → F) : eval x D.det=(B*M.map (eval x)).det := by
    have hconst : (B.map (MvPolynomial.C : F →+* MvPolynomial P F)).map
        (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D=_ from rfl,
      Matrix.map_mul,hconst]
  have hvalue : eval x₀ D.det=1 := by rw [hEval,← show A=M.map (eval x₀) from rfl,hBA,Matrix.det_one]
  refine ⟨D.det,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [hEval] at hx
    have hi : Function.Injective (B*M.map (eval x)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro v w h
    apply hi
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]

theorem common_injective {K P : Type} [Fintype K] [Infinite F]
    (I U : K → Type) [∀ k,Fintype (I k)] [∀ k,Fintype (U k)]
    (M : ∀ k,Matrix (I k) (U k) (MvPolynomial P F))
    (h : ∀ k,∃ x : P → F,Function.Injective ((M k).map (eval x)).mulVec) :
    ∃ x : P → F,∀ k,Function.Injective ((M k).map (eval x)).mulVec := by
  classical
  choose x hx using h
  choose Q hQ hgood using fun k => injectivity_polynomial (M k) (x k) (hx k)
  have hprod : (∏ k,Q k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hQ k)
  have he : ∃ v : P → F,eval v (∏ k,Q k) ≠ 0 := by
    by_contra! hn
    apply hprod
    apply MvPolynomial.funext
    intro v
    rw [hn v,map_zero]
  obtain ⟨v,hv⟩ := he
  have H : (∏ k,eval v (Q k)) ≠ 0 := by simpa only [map_prod] using hv
  exact ⟨v,fun k => hgood k v
    (Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ k))⟩


theorem injective_map {L I U : Type} [Field L] [Fintype I] [Fintype U]
    (f : F →+* L) (A : Matrix I U F)
    (h : Function.Injective A.mulVec) :
    Function.Injective (A.map f).mulVec := by
  classical
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  have hleft : B.map f * A.map f=1 := by
    rw [← Matrix.map_mul,hBA]
    ext i j
    by_cases h : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,h]
  intro v w he
  have H := congrArg (B.map f).mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.one_mulVec] at H
  exact H

/-- Any nonnegative entry exponent is allowed, including a degree-one
overlapping mask or a high-degree ordered torus degeneration. -/
noncomputable def weighted {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) : Matrix I U (MvPolynomial Unit F) :=
  fun i j => C (A i j) * X () ^ e i j

theorem weighted_eval {I U : Type} (A : Matrix I U F)
    (e : I → U → ℕ) (t : F) :
    (weighted A e).map (eval (fun _ : Unit => t)) =
      (Matrix.of (fun i j => A i j * t ^ e i j)) := by
  ext i j
  simp [weighted,Matrix.map_apply]

theorem nonzero_parameter {I U : Type} [Fintype I] [Fintype U] [Infinite F]
    (A : Matrix I U F) (e : I → U → ℕ)
    (h : Function.Injective
      (Matrix.of (fun i j => A i j * (0:F)^e i j)).mulVec) :
    ∃ t : F, t≠0 ∧ Function.Injective
      (Matrix.of (fun i j => A i j * t^e i j)).mulVec := by
  have h0 : Function.Injective
      ((weighted A e).map (eval (fun _ : Unit => (0:F)))).mulVec := by
    rw [weighted_eval]
    exact h
  obtain ⟨Q,hQ,hgood⟩ := injectivity_polynomial (weighted A e) (fun _ => 0) h0
  have hn : Q*X () ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → F,eval v (Q*X ()) ≠ 0 := by
    by_contra! H
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  have hi := hgood v (mul_ne_zero_iff.mp hv).1
  rw [hc,weighted_eval] at hi
  exact hi

end Specialization

section Transfer

variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I]

noncomputable def liftParams (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I J (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun i j => rename Sum.inl (M i j)

noncomputable def rightParams :
    Matrix J I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  fun j i => X (.inr (j,i))

noncomputable def universalProduct (M : Matrix I J (MvPolynomial P ℤ)) :
    Matrix I I (MvPolynomial (P ⊕ (J × I)) ℤ) :=
  liftParams M * rightParams

noncomputable def universalDet (M : Matrix I J (MvPolynomial P ℤ)) :
    MvPolynomial (P ⊕ (J × I)) ℤ :=
  Matrix.det (universalProduct M)

/-- Evaluate the determinant with the extra variables interpreted as
the entries of a candidate right inverse. -/
theorem eval_universalDet {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (v : P ⊕ (J × I) → K) :
    eval₂Hom (Int.castRingHom K) v (universalDet M) =
      (M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) *
        (Matrix.of (fun j i => v (.inr (j,i))))).det := by
  classical
  let E := eval₂Hom (Int.castRingHom K) v
  have hL : (liftParams M).map E =
      M.map (eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl)) := by
    ext i j
    change eval₂Hom (Int.castRingHom K) v (rename Sum.inl (M i j)) =
      eval₂Hom (Int.castRingHom K) (v ∘ Sum.inl) (M i j)
    rw [eval₂Hom_rename]
  have hR : (rightParams (I:=I) (J:=J) (P:=P)).map E =
      (Matrix.of (fun j i => v (.inr (j,i)))) := by
    ext j i
    simp [rightParams,E,Matrix.map_apply]
  change E (Matrix.det (universalProduct M))=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  have hprod : (universalProduct M).map E = (liftParams M).map E *
      (rightParams (I:=I) (J:=J) (P:=P)).map E := by
    unfold universalProduct
    exact Matrix.map_mul
  rw [hprod,hL,hR]

/-- A surjective specialization of an integer-polynomial matrix over
ANY field, including an infinite extension of ZMod 1009, yields a
surjective complex specialization. No field embedding from positive
characteristic into C is asserted or required. -/
theorem transfer_surjective {K : Type} [Field K]
    (M : Matrix I J (MvPolynomial P ℤ))
    (x : P → K)
    (h : Function.Surjective (M.map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ z : P → ℂ,
      Function.Surjective (M.map (eval₂Hom (Int.castRingHom ℂ) z)).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let v : P ⊕ (J × I) → K := Sum.elim x (fun q => B q.1 q.2)
  have hvL : v ∘ Sum.inl=x := rfl
  have hvR : (Matrix.of (fun j i => v (.inr (j,i))))=B := rfl
  have hvalue : eval₂Hom (Int.castRingHom K) v (universalDet M)=1 := by
    rw [eval_universalDet,hvL,hvR,hB,Matrix.det_one]
  have hZ : universalDet M≠0 := by
    intro hz
    rw [hz,map_zero] at hvalue
    exact zero_ne_one hvalue
  let D : MvPolynomial (P ⊕ (J × I)) ℂ :=
    MvPolynomial.map (Int.castRingHom ℂ) (universalDet M)
  have hD : D≠0 := by
    intro hz
    apply hZ
    apply MvPolynomial.map_injective (Int.castRingHom ℂ)
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    rw [map_zero]
    exact hz
  have hex : ∃ w : P ⊕ (J × I) → ℂ, eval w D≠0 := by
    by_contra! hh
    apply hD
    apply MvPolynomial.funext
    intro w
    rw [hh w,map_zero]
  obtain ⟨w,hw⟩ := hex
  have hE : eval₂Hom (Int.castRingHom ℂ) w (universalDet M)≠0 := by
    change eval₂ (Int.castRingHom ℂ) w (universalDet M)≠0
    rw [eval₂_eq_eval_map]
    exact hw
  rw [eval_universalDet] at hE
  let A := M.map (eval₂Hom (Int.castRingHom ℂ) (w ∘ Sum.inl))
  let B' : Matrix J I ℂ := fun j i => w (.inr (j,i))
  have hs : Function.Surjective (A*B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hE))
  refine ⟨w ∘ Sum.inl,?_⟩
  intro y
  obtain ⟨u,hu⟩ := hs y
  exact ⟨B'.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end Transfer

section Tangent
abbrev Cells (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Params (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Literal universal three-arm tangent. All coefficients lie in Z. -/
noncomputable def tangentZ (a b c r : ℕ) :
    Matrix (Cells a b c) (Params a b c r) (MvPolynomial (Params a b c r) ℤ) :=
  fun (i,j,k) (t,s) => match s with
    | .inl v => if v=i then X (t,.inr (.inl j))*X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then X (t,.inl i)*X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then X (t,.inl i)*X (t,.inr (.inl j)) else 0

theorem tangent_action {K : Type} [Field K] {a b c r : ℕ}
    (p q : Params a b c r → K) (i : Fin a) (j : Fin b) (k : Fin c) :
    ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) p)).mulVec q (i,j,k) =
      ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
        p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
  change (∑ s : Params a b c r,
    eval₂Hom (Int.castRingHom K) p (tangentZ a b c r (i,j,k) s)*q s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangentZ,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

/-- Transfer directly to the exact original bounded integer grid.
The auxiliary inverse variables do not enlarge that grid. -/
theorem bounded_of_field_witness {K : Type} [Field K] {a b c r : ℕ}
    (x : Params a b c r → K)
    (h : Function.Surjective
      ((tangentZ a b c r).map (eval₂Hom (Int.castRingHom K) x)).mulVec) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1),
    ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
    ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1),
      ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  obtain ⟨p,hp⟩ := transfer_surjective (tangentZ a b c r) x h
  apply BoundedGrid.bounded_of_witness
  refine ⟨fun t i => p (t,.inl i),fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)),?_⟩
  intro T
  obtain ⟨q,hq⟩ := hp (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangent_action p q i j k)

end Tangent

#print axioms injective_map
#print axioms common_injective
#print axioms nonzero_parameter
#print axioms transfer_surjective
#print axioms bounded_of_field_witness

end ResearchVerification.Friedland.SquareH2.FieldPolynomialTransfer
