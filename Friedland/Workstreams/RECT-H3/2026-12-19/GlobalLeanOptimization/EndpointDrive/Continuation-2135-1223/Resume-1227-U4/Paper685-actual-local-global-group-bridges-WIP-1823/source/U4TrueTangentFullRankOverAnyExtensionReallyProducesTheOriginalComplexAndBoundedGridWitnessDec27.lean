import SharedSpineActualMatrixCoordinatePivot
import ContactOpen
import Target
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
namespace RectangularH3.PaperPencil
open Matrix Module MvPolynomial
open scoped BigOperators
noncomputable section

/-- Surjectivity attained in a field extension is not an extra geometric
supplier: one nonzero ORIGINAL polynomial square minor gives a genuine
complex specialization of the same full matrix. -/
theorem v24_original_polynomial_matrix_surjectivity_over_any_complex_field_extension_has_a_true_complex_specialization_dec27
    {E I J P : Type} [Field E] [Algebra ℂ E] [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial P ℂ)) (v : P → E)
    (surj : Function.Surjective (M.map (MvPolynomial.eval₂Hom (algebraMap ℂ E) v)).mulVec) :
    ∃ u : P → ℂ,Function.Surjective (M.map (MvPolynomial.eval u)).mulVec := by
  classical
  let f := MvPolynomial.eval₂Hom (algebraMap ℂ E) v
  let A := M.map f
  let w := Fintype.card I
  have rk : A.rank=w := by
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr surj,Submodule.finrank_top,Module.finrank_pi]
  obtain ⟨I',J',_,er,ec,hp⟩ :=
    RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot A w rk
  let minor : Matrix (Fin w) (Fin w) (MvPolynomial P ℂ) :=
    M.submatrix (fun i=>er(.inl i)) (fun j=>ec(.inl j))
  have mapMinor : minor.map f=A.submatrix (fun i=>er(.inl i)) (fun j=>ec(.inl j)):=rfl
  have nz : minor.det≠0 := by
    intro h
    have q:=f.map_det minor
    rw [h,map_zero,mapMinor] at q
    exact hp q.symm
  obtain ⟨u,hn⟩ : ∃ u : P→ℂ,eval u minor.det≠0 := by
    by_contra! no
    apply nz
    apply MvPolynomial.funext
    intro z
    rw [no,map_zero]
  let C := M.map (eval u)
  have cdet : (C.submatrix (fun i=>er(.inl i)) (fun j=>ec(.inl j))).det≠0 := by
    have e:minor.map (eval u)=C.submatrix (fun i=>er(.inl i)) (fun j=>ec(.inl j)):=rfl
    rw [(eval u).map_det,e] at hn
    exact hn
  have mass : w≤C.rank := by
    have y: (C.submatrix (fun i=>er(.inl i)) (fun j=>ec(.inl j))).rank=w := by
      rw [Matrix.rank_of_det_ne_zero cdet,Fintype.card_fin]
    exact y ▸ C.rank_submatrix_le _ _
  refine ⟨u,LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have t : C.rank≤w := by exact C.rank_le_card_height
  have eq:C.rank=w:=le_antisymm t mass
  rw [Module.finrank_pi]
  exact eq

/-- Literal three-arm tangent matrix over an arbitrary field, with actual
original rank-many points retained. -/
def trueNativeTangentDec27 {K : Type} [Field K] {a b c r : ℕ}
    (x : Fin r→Fin a→K)(y : Fin r→Fin b→K)(z : Fin r→Fin c→K) :
    Matrix (Fin a×Fin b×Fin c) (Fin r×(Fin a⊕(Fin b⊕Fin c))) K :=
 fun (i,j,k) (t,s)=>
 match s with
 | .inl u=>if u=i then y t j*z t k else 0
 | .inr (.inl v)=>if v=j then x t i*z t k else 0
 | .inr (.inr w)=>if w=k then x t i*y t j else 0

theorem true_native_tangent_action_dec27 {K : Type} [Field K] {a b c r : ℕ}
    (x : Fin r→Fin a→K)(y : Fin r→Fin b→K)(z : Fin r→Fin c→K)
    (q : Fin r×(Fin a⊕(Fin b⊕Fin c))→K) (i : Fin a)(j : Fin b)(k : Fin c) :
    (trueNativeTangentDec27 x y z).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i)*(y t j*z t k)+x t i*(q (t,.inr (.inl j))*z t k)+
       x t i*(y t j*q (t,.inr (.inr k)))) := by
  classical
  change (∑ s:Fin r×(Fin a⊕(Fin b⊕Fin c)),
    trueNativeTangentDec27 x y z (i,j,k) s * q s)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [trueNativeTangentDec27,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

/-- Exact dual tangent equations in the original coordinates. -/
def trueNativeAllTangentAnnihilatorDec27 {K : Type} [Field K] {a b c r : ℕ}
    (x : Fin r→Fin a→K)(y : Fin r→Fin b→K)(z : Fin r→Fin c→K)
    (F : Fin a→Fin b→Fin c→K) : Prop :=
 (∀ t i, (∑ j : Fin b,∑ k : Fin c,F i j k*(y t j*z t k))=0) ∧
 (∀ t j, (∑ i : Fin a,∑ k : Fin c,F i j k*(x t i*z t k))=0) ∧
 (∀ t k, (∑ i : Fin a,∑ j : Fin b,F i j k*(x t i*y t j))=0)

theorem true_native_no_nonzero_original_three_arm_annihilator_forces_full_row_rank_dec27
    {K : Type} [Field K] {a b c r : ℕ}
    (x : Fin r→Fin a→K)(y : Fin r→Fin b→K)(z : Fin r→Fin c→K)
    (elim : ∀ F : Fin a→Fin b→Fin c→K, trueNativeAllTangentAnnihilatorDec27 x y z F →
      ∀ i j k,F i j k=0) :
    Function.Surjective (trueNativeTangentDec27 x y z).mulVec := by
  classical
  let A:=trueNativeTangentDec27 x y z
  let I:=Fin a×Fin b×Fin c
  have inj : Function.Injective Aᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    let F (i : Fin a)(j : Fin b)(k : Fin c):K:=v (i,j,k)
    have read : trueNativeAllTangentAnnihilatorDec27 x y z F := by
      refine ⟨?_,?_,?_⟩
      · intro t i
        have h:=congrFun hv (t,.inl i)
        change (∑ s:I,(trueNativeTangentDec27 x y z s (t,.inl i))*v s)=0 at h
        simp only [I,Fintype.sum_prod_type,trueNativeTangentDec27,ite_mul,zero_mul] at h
        simpa [F,Finset.sum_ite_eq',mul_comm] using h
      · intro t j
        have h:=congrFun hv (t,.inr (.inl j))
        change (∑ s:I,(trueNativeTangentDec27 x y z s (t,.inr (.inl j)))*v s)=0 at h
        simp only [I,Fintype.sum_prod_type,trueNativeTangentDec27,ite_mul,zero_mul] at h
        simpa [F,Finset.sum_ite_eq',mul_comm] using h
      · intro t k
        have h:=congrFun hv (t,.inr (.inr k))
        change (∑ s:I,(trueNativeTangentDec27 x y z s (t,.inr (.inr k)))*v s)=0 at h
        simp only [I,Fintype.sum_prod_type,trueNativeTangentDec27,ite_mul,zero_mul] at h
        simpa [F,Finset.sum_ite_eq',mul_comm] using h
    funext ⟨i,j,k⟩
    exact elim F read i j k
  have rr : A.rank=finrank K (I→K) := by
    rw [← Matrix.rank_transpose]
    exact LinearMap.finrank_range_of_inj inj
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq rr)

/-- The actual marks may first be constructed in any field extension of
complex numbers, e.g. the fraction field of a finite polynomial ring
where the common mark coordinates are algebraically independent. This
does not change the final marks-first exact integer grid statement. -/
theorem v24_original_no_annihilator_over_any_complex_extension_gives_the_actual_bounded_grid_dec27
    {E : Type} [Field E] [Algebra ℂ E] {a b c r : ℕ}
    (x : Fin r→Fin a→E)(y : Fin r→Fin b→E)(z : Fin r→Fin c→E)
    (elim : ∀ F : Fin a→Fin b→Fin c→E, trueNativeAllTangentAnnihilatorDec27 x y z F →
      ∀ i j k,F i j k=0) : GridSpan a b c r := by
  classical
  let J:=Fin r×(Fin a⊕(Fin b⊕Fin c))
  let I:=Fin a×Fin b×Fin c
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s)=>
    match s with
    | .inl u=>if u=i then MvPolynomial.X (t,.inr (.inl j))*MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v)=>if v=j then MvPolynomial.X (t,.inl i)*MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr w)=>if w=k then MvPolynomial.X (t,.inl i)*MvPolynomial.X (t,.inr (.inl j)) else 0
  let marks : J→E := fun (t,s)=>s.elim (x t) (Sum.elim (y t) (z t))
  have H : M.map (MvPolynomial.eval₂Hom (algebraMap ℂ E) marks)=trueNativeTangentDec27 x y z := by
    ext ⟨i,j,k⟩ ⟨t,s⟩
    rcases s with u|v|w <;> simp [M,marks,trueNativeTangentDec27,apply_ite]
  have surj := true_native_no_nonzero_original_three_arm_annihilator_forces_full_row_rank_dec27 x y z elim
  rw [←H] at surj
  obtain ⟨u,hu⟩ := v24_original_polynomial_matrix_surjectivity_over_any_complex_field_extension_has_a_true_complex_specialization_dec27 M marks surj
  let X (t : Fin r)(i : Fin a):ℂ:=u (t,.inl i)
  let Y (t : Fin r)(j : Fin b):ℂ:=u (t,.inr (.inl j))
  let Z (t : Fin r)(k : Fin c):ℂ:=u (t,.inr (.inr k))
  have Hc : M.map (MvPolynomial.eval u)=trueNativeTangentDec27 X Y Z := by
    ext ⟨i,j,k⟩ ⟨t,s⟩
    rcases s with i|j|k <;> simp [M,X,Y,Z,trueNativeTangentDec27,apply_ite]
  rw [Hc] at hu
  apply grid_of_complex
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := hu (fun (i,j,k)=>T i j k)
  refine ⟨fun t i=>q (t,.inl i),fun t j=>q (t,.inr (.inl j)),fun t k=>q (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (true_native_tangent_action_dec27 X Y Z q i j k)

/-- One actual independent original mark table without a transcendence
claim about finite complex subsets over themselves. -/
theorem v24_fraction_field_original_mark_coordinates_are_algebraically_independent_dec27 (J : Type) :
 AlgebraicIndependent ℂ
   (fun j : J => algebraMap (MvPolynomial J ℂ) (FractionRing (MvPolynomial J ℂ)) (MvPolynomial.X j)) := by
  let f := IsScalarTower.toAlgHom ℂ (MvPolynomial J ℂ) (FractionRing (MvPolynomial J ℂ))
  exact (MvPolynomial.algebraicIndependent_X J ℂ).map' (f:=f)
    (IsFractionRing.injective _ _)

#print axioms v24_original_polynomial_matrix_surjectivity_over_any_complex_field_extension_has_a_true_complex_specialization_dec27
#print axioms true_native_no_nonzero_original_three_arm_annihilator_forces_full_row_rank_dec27
#print axioms v24_original_no_annihilator_over_any_complex_extension_gives_the_actual_bounded_grid_dec27
#print axioms v24_fraction_field_original_mark_coordinates_are_algebraically_independent_dec27
end
end RectangularH3.PaperPencil
