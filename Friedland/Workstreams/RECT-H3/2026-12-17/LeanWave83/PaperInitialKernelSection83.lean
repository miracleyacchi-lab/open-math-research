import PaperSchurOnArc83

/-! An initial kernel vector extends on a genuine polynomial section;
in particular its differentiated equation gives a lift of the actual
coefficient derivative, without assuming this lift in advance. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial
variable {K P F R J : Type*} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
    [Fintype F] [Fintype R]

theorem initial_section83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : (jet0Mat83 A).det ≠ 0)
    (hr : ∀ t : K, (A.det).eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
          Fintype.card P)
    (p₀ : Matrix P J K) (q₀ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0) :
    ∃ p : Matrix P J K[X], ∃ q : Matrix F J K[X],
      A*p+B*q=0 ∧ C₁*p+D*q=0 ∧ jet0Mat83 p=p₀ ∧ jet0Mat83 q=q₀ := by
  let d := A.det
  let v := d.eval 0
  have hv : v ≠ 0 := fun hz => hA (((evalRingHom (0 : K)).map_det A).symm.trans hz)
  have hd : A.det ≠ 0 := by
    intro h
    apply hv
    change eval 0 A.det = 0
    rw [h,eval_zero]
  let f := affineMat83 (v⁻¹ • q₀) 0
  let q := d • f
  let p := -(A.adjugate * (B*f))
  have hq0 : jet0Mat83 q=q₀ := by
    change jet0Mat83 (d • f)=_
    rw [jet0_smul83,(affine_jets83 _ _).1]
    change v • (v⁻¹ • q₀)=q₀
    rw [smul_smul,mul_inv_cancel₀ hv,one_smul]
  have ht : A*p+B*q=0 := by
    change A * -(A.adjugate * (B*f)) + B*(d • f)=0
    rw [Matrix.mul_neg,←Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,neg_add_cancel]
  have hp0 : jet0Mat83 p=p₀ := by
    have h := congrArg jet0Mat83 ht
    have hz : jet0Mat83 (0 : Matrix P J K[X]) = 0 := by
      apply Matrix.ext; intro i j; simp [jet0Mat83]
    rw [jet0_add83,jet0_mul83,jet0_mul83,hq0,hz] at h
    exact pivot_left_cancel83 hA (add_right_cancel (h.trans h0.symm))
  exact ⟨p,q,ht,schur_full_equations83 A B C₁ D hd (schur_for_rank_arc83 A B C₁ D hd hr) p q ht,hp0,hq0⟩

theorem initial_derivative_exists83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : (jet0Mat83 A).det ≠ 0)
    (hr : ∀ t : K, (A.det).eval t ≠ 0 →
      finrank K (LinearMap.range (blockMap83 (A.map (evalRingHom t))
        (B.map (evalRingHom t)) (C₁.map (evalRingHom t)) (D.map (evalRingHom t)))) ≤
          Fintype.card P)
    (p₀ : Matrix P J K) (q₀ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0) :
    ∃ (dp : Matrix P J K) (dq : Matrix F J K),
        jet1Mat83 A*p₀ + jet0Mat83 A*dp + (jet1Mat83 B*q₀ + jet0Mat83 B*dq) = 0 ∧
        jet1Mat83 C₁*p₀ + jet0Mat83 C₁*dp + (jet1Mat83 D*q₀ + jet0Mat83 D*dq) = 0 := by
  obtain ⟨p,q,hT,hB,hp,hq⟩ := initial_section83 A B C₁ D hA hr p₀ q₀ h0
  refine ⟨jet1Mat83 p,jet1Mat83 q,?_⟩
  constructor
  · have h := congrArg jet1Mat83 hT
    have hz : jet1Mat83 (0 : Matrix P J K[X])=0 := by
      apply Matrix.ext; intro i j; simp [jet1Mat83]
    rwa [jet1_add83,jet1_mul83,jet1_mul83,hp,hq,hz] at h
  · have h := congrArg jet1Mat83 hB
    have hz : jet1Mat83 (0 : Matrix R J K[X])=0 := by
      apply Matrix.ext; intro i j; simp [jet1Mat83]
    rwa [jet1_add83,jet1_mul83,jet1_mul83,hp,hq,hz] at h

#print axioms initial_derivative_exists83
end RectangularH3.Paper
