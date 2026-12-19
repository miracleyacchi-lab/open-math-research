import ProjectiveParameters

/-! PROJECTIVE_RECORD §§2–3. A direct transpose calculation for the
actual owner map Φ. No dimension count substitutes for injectivity. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section

variable {K I J A T U D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype D]

/-- A genuine dual dependence vanishes, since the pairing is zero on
all values of one common interpolation operator. -/
theorem Interpolates.dual_zero {F : Matrix D J K} {x : I → J → K}
    (h : Interpolates F x) (φ : I → D → K)
    (hp : ∀ i, ∑ d, φ i d * (F *ᵥ x i) d = 0)
    (hc : ∀ j d, ∑ i, x i j * φ i d = 0) : φ = 0 := by
  classical
  have hy (y : I → D → K) : ∑ i, ∑ d, φ i d * y i d = 0 := by
    obtain ⟨B,s,hB⟩ := h y
    simp_rw [← hB,mul_add,Finset.sum_add_distrib]
    have hrad (i : I) : ∑ d, φ i d * (s i * (F *ᵥ x i) d) = 0 := by
      simp_rw [mul_left_comm (φ i _) (s i),← Finset.mul_sum,hp,mul_zero]
    simp_rw [hrad,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    simp_rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = B d j * ∑ i, x i j * φ i d := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm (φ i d) _ |>.trans (mul_assoc _ _ _)
      _ = 0 := by rw [hc,mul_zero]
  funext i d
  simpa using hy (fun j t => if i=j then (if d=t then 1 else 0) else 0)

variable [Fintype A] [Fintype T] [Fintype U]
/-- Tail vector coefficients and marked coordinate contractions, exactly the
two components of the local column map Φ from PROJECTIVE_RECORD §2. -/
def phi (F : Matrix D (A ⊕ T) K) (x : U → A ⊕ T → K) (v : U → D → K) :
    (T × D) ⊕ A → K :=
  Sum.elim (fun p => ∑ u, x u (.inr p.1) * v u p.2)
    (fun a => ∑ d, (∑ u, x u (.inl a) * v u d) * F d (.inl a))

variable [DecidableEq A] [DecidableEq T]
/-- Injectivity at zero with the actual moving-mark orthogonality constraints.
Reconstruct the omitted anchor covectors, rather than estimating dimensions. -/
theorem Interpolates.phi_zero {F : Matrix D (A ⊕ T) K} {x : U → A ⊕ T → K}
    (h : Interpolates F (anchored x)) (v : U → D → K)
    (hp : ∀ u, ∑ d, v u d * (F *ᵥ x u) d = 0)
    (hz : phi F x v = 0) : v = 0 := by
  let w : A ⊕ U → D → K :=
    Sum.elim (fun a d => -(∑ u, x u (.inl a) * v u d)) v
  have hor : ∀ i, ∑ d, w i d * (F *ᵥ anchored x i) d = 0 := by
    rintro (a|u)
    · have ha := congrFun hz (.inr a)
      change ∑ d, (∑ u, x u (.inl a) * v u d) * F d (.inl a) = 0 at ha
      simp [w,anchored,Finset.sum_neg_distrib,ha]
    · exact hp u
  have hcoef : ∀ j d, ∑ i, anchored x i j * w i d = 0 := by
    rintro (a|t) d
    · simp [Fintype.sum_sum_type,anchored,Pi.single_apply,w]
    · have ht := congrFun hz (.inl (t,d))
      change ∑ u, x u (.inr t) * v u d = 0 at ht
      simp [Fintype.sum_sum_type,anchored,w,ht]
  have hw := h.dual_zero w hor hcoef
  exact funext fun u => congrFun hw (.inr u)

theorem Interpolates.phi_injective {F : Matrix D (A ⊕ T) K} {x : U → A ⊕ T → K}
    (h : Interpolates F (anchored x)) (v z : U → D → K)
    (hp : ∀ u, ∑ d, v u d * (F *ᵥ x u) d = 0)
    (hq : ∀ u, ∑ d, z u d * (F *ᵥ x u) d = 0)
    (he : phi F x v = phi F x z) : v = z := by
  apply sub_eq_zero.mp
  apply h.phi_zero
  · intro u
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,hp,hq,sub_self]
  · have sub : phi F x (v-z) = phi F x v - phi F x z := by
      funext p
      cases p <;> simp only [phi,Sum.elim_inl,Sum.elim_inr,Pi.sub_apply,mul_sub,
        sub_mul,Finset.sum_sub_distrib]
    rw [sub,he,sub_self]

#print axioms Interpolates.dual_zero
#print axioms Interpolates.phi_injective
end
end RectangularH3.Projective
