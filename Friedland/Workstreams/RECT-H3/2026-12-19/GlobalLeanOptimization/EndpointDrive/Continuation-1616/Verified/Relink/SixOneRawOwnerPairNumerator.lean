import SixOneRawOwnerThreeRestrictions
import SixOneOwnerProjectionOpen
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
open scoped BigOperators
noncomputable section

def rawOwnerPairNumerator {G B I₁ I₂ : Type*} [Fintype B] [DecidableEq B]
    (u g : G) (r₁ : I₁ → B) (r₂ : I₂ → B) :
    Matrix (I₁ ⊕ I₂) B (MvPolynomial (G × B × B) ℂ) :=
  Matrix.of fun i j => i.elim (fun a => (rawOwnerFrame u).adjugate (r₁ a) j)
    (fun b => (rawOwnerFrame g).adjugate (r₂ b) j)

def rawOwnerProjection {G B I : Type*} [Fintype B] [DecidableEq B]
    (x : G × B × B → ℂ) (g : G) (r : I → B) :
    (B → ℂ) →ₗ[ℂ] (I → ℂ) :=
  ((((rawOwnerFrame g).map (eval x))⁻¹ : Matrix B B ℂ).submatrix r id).mulVecLin

theorem rawOwnerPairNumerator_restrict_onto
    {G B I₁ I₂ : Type*} [Fintype B] [DecidableEq B] [Fintype I₁] [Fintype I₂]
    [DecidableEq (I₁ ⊕ I₂)] (x : G × B × B → ℂ) (u g : G)
    (r₁ : I₁ → B) (r₂ : I₂ → B) (sel : I₁ ⊕ I₂ ↪ B)
    (hu : eval x (rawOwnerFrame (B:=B) u).det ≠ 0)
    (hg : eval x (rawOwnerFrame (B:=B) g).det ≠ 0)
    (h : eval x ((rawOwnerPairNumerator u g r₁ r₂).submatrix id sel).det ≠ 0) :
    Surjective ((rawOwnerProjection x g r₂).domRestrict
      (LinearMap.ker (rawOwnerProjection x u r₁))) := by
  classical
  let A := (rawOwnerPairNumerator u g r₁ r₂).map (eval x)
  let D : I₁ ⊕ I₂ → ℂ := Sum.elim (fun _ => eval x (rawOwnerFrame (B:=B) u).det)
    (fun _ => eval x (rawOwnerFrame (B:=B) g).det)
  let S : Matrix (I₁ ⊕ I₂) B ℂ := Matrix.of fun i j =>
    i.elim (fun a => (((rawOwnerFrame u).map (eval x))⁻¹ : Matrix B B ℂ) (r₁ a) j)
      (fun b => (((rawOwnerFrame g).map (eval x))⁻¹ : Matrix B B ℂ) (r₂ b) j)
  have hscale : A = Matrix.diagonal D * S := by
    ext i j
    cases i with
    | inl a =>
      rw [Matrix.diagonal_mul]
      change eval x ((rawOwnerFrame u).adjugate (r₁ a) j) = _
      exact congrFun (congrFun (rawOwner_inv_numerator x u hu) (r₁ a)) j
    | inr b =>
      rw [Matrix.diagonal_mul]
      change eval x ((rawOwnerFrame g).adjugate (r₂ b) j) = _
      exact congrFun (congrFun (rawOwner_inv_numerator x g hg) (r₂ b)) j
  have hsub : A.submatrix id sel = Matrix.diagonal D * S.submatrix id sel := by
    rw [hscale]
    ext i j
    simp [Matrix.diagonal_mul]
  have h' : (A.submatrix id sel).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.submatrix_map] at h
    exact h
  rw [hsub,Matrix.det_mul] at h'
  have hS : Surjective (S.submatrix id sel).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (mul_ne_zero_iff.mp h').2.isUnit)
  have hful : Surjective S.mulVec := by
    have he : LinearMap.range (S.submatrix id sel).mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hS
    rw [Matrix.range_mulVecLin] at he
    change Surjective S.mulVecLin
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin]
    apply top_unique
    rw [← he]
    exact Submodule.span_mono (by
      rintro _ ⟨j,rfl⟩
      exact ⟨sel j,rfl⟩)
  apply owner_onto_of_stacked_onto
  intro y
  obtain ⟨x',hx'⟩ := hful (Sum.elim y.1 y.2)
  exact ⟨x',Prod.ext (funext fun i => congrFun hx' (Sum.inl i))
    (funext fun i => congrFun hx' (Sum.inr i))⟩

theorem rawOwnerPairNumerator_minor_ne
    {G B I₁ I₂ D₁ D₂ : Type*} [DecidableEq G] [Fintype B] [DecidableEq B]
    [Fintype I₁] [Fintype I₂] [Fintype D₁] [Fintype D₂] [DecidableEq (I₁ ⊕ I₂)]
    (u g : G) (hug : u ≠ g) (lay₁ : I₁ ⊕ D₁ ≃ B) (lay₂ : I₂ ⊕ D₂ ≃ B)
    (sel : I₁ ⊕ I₂ ↪ B) :
    ((rawOwnerPairNumerator u g (fun j => lay₁ (Sum.inl j))
      (fun j => lay₂ (Sum.inl j))).submatrix id sel).det ≠ 0 := by
  classical
  let A₁ : Matrix I₁ (I₁ ⊕ I₂) ℂ := Matrix.of fun i j => if j = Sum.inl i then 1 else 0
  let A₂ : Matrix I₂ (I₁ ⊕ I₂) ℂ := Matrix.of fun i j => if j = Sum.inr i then 1 else 0
  have ha₁ : Surjective A₁.mulVec := by
    intro x
    refine ⟨Sum.elim x 0,?_⟩
    funext i
    simp only [A₁,mulVec,dotProduct,Matrix.of_apply]
    rw [Finset.sum_eq_single (Sum.inl i)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have ha₂ : Surjective A₂.mulVec := by
    intro x
    refine ⟨Sum.elim 0 x,?_⟩
    funext i
    simp only [A₂,mulVec,dotProduct,Matrix.of_apply]
    rw [Finset.sum_eq_single (Sum.inr i)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  obtain ⟨F₁,hd₁,hF₁⟩ := rawOwner_realize_restriction lay₁ sel A₁ ha₁
  obtain ⟨F₂,hd₂,hF₂⟩ := rawOwner_realize_restriction lay₂ sel A₂ ha₂
  let x (p : G × B × B) : ℂ := (if p.1=u then F₁ else F₂) p.2.1 p.2.2
  have hx₁ : (rawOwnerFrame u).map (eval x) = F₁ := by ext; simp [rawOwnerFrame,x]
  have hx₂ : (rawOwnerFrame g).map (eval x) = F₂ := by ext; simp [rawOwnerFrame,x,Ne.symm hug]
  have hu : eval x (rawOwnerFrame (B:=B) u).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hx₁]; exact hd₁
  have hg : eval x (rawOwnerFrame (B:=B) g).det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hx₂]; exact hd₂
  let D : I₁ ⊕ I₂ → ℂ := Sum.elim (fun _ => eval x (rawOwnerFrame (B:=B) u).det)
    (fun _ => eval x (rawOwnerFrame (B:=B) g).det)
  have he : ((rawOwnerPairNumerator u g (fun j => lay₁ (Sum.inl j))
      (fun j => lay₂ (Sum.inl j))).submatrix id sel).map (eval x) = Matrix.diagonal D := by
    ext i j
    cases i with
    | inl i =>
      have hread := congrFun (congrFun (rawOwner_inv_numerator x u hu) (lay₁ (Sum.inl i))) (sel j)
      change eval x ((rawOwnerFrame u).adjugate (lay₁ (Sum.inl i)) (sel j)) = _
      change eval x ((rawOwnerFrame u).adjugate (lay₁ (Sum.inl i)) (sel j)) =
        eval x (rawOwnerFrame (B:=B) u).det *
          ((((rawOwnerFrame u).map (eval x))⁻¹ : Matrix B B ℂ) (lay₁ (Sum.inl i)) (sel j)) at hread
      rw [hread,hx₁,hF₁]
      by_cases h : j = Sum.inl i
      · subst j; simp [D,A₁]
      · simp [D,A₁,h,Ne.symm h]
    | inr i =>
      have hread := congrFun (congrFun (rawOwner_inv_numerator x g hg) (lay₂ (Sum.inl i))) (sel j)
      change eval x ((rawOwnerFrame g).adjugate (lay₂ (Sum.inl i)) (sel j)) = _
      change eval x ((rawOwnerFrame g).adjugate (lay₂ (Sum.inl i)) (sel j)) =
        eval x (rawOwnerFrame (B:=B) g).det *
          ((((rawOwnerFrame g).map (eval x))⁻¹ : Matrix B B ℂ) (lay₂ (Sum.inl i)) (sel j)) at hread
      rw [hread,hx₂,hF₂]
      by_cases h : j = Sum.inr i
      · subst j; simp [D,A₂]
      · simp [D,A₂,h,Ne.symm h]
  intro hz
  have h := congrArg (MvPolynomial.eval x) hz
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he,Matrix.det_diagonal,map_zero] at h
  apply (Finset.prod_ne_zero_iff.mpr ?_) h
  rintro (i|i) _
  · exact hu
  · exact hg
end
end RectangularH3.FirstAxes.SixOne
