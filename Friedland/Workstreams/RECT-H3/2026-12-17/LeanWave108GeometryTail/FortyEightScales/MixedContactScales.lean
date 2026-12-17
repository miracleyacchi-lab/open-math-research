import MixedContactLocal

/-! Local projectivization of the actual restricted Hessian radical.
    Both scaling directions disappear, before taking any quotient by
    the radials at *other* labels. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
open scoped Matrix
noncomputable section

variable {r a b c : ℕ}

def scaling (x : Fin a → ℂ) (y : Fin b → ℂ) :
    (ℂ × ℂ) →ₗ[ℂ] (PairIndex a b → ℂ) where
  toFun p := Sum.elim (p.1 • x) (p.2 • y)
  map_add' p q := by funext i; cases i <;> simp [add_mul]
  map_smul' α p := by funext i; cases i <;> simp [mul_assoc]

abbrev scales (x : Fin a → ℂ) (y : Fin b → ℂ) := LinearMap.range (scaling x y)

theorem scales_two (x : Fin a → ℂ) (y : Fin b → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    finrank ℂ (scales x y) = 2 := by
  have hi : Function.Injective (scaling x y) := by
    intro p q h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    exact Prod.ext (mul_right_cancel₀ hi (congrFun h (.inl i)))
      (mul_right_cancel₀ hj (congrFun h (.inr j)))
  rw [scales, LinearMap.finrank_range_of_inj hi,Module.finrank_prod]
  simp

/-- No maximal rank or general position is needed to annihilate the
    two affine scaling directions. -/
theorem scales_D (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0) (t : Fin r) (p : ℂ × ℂ) :
    pairD z T t *ᵥ scaling (xAt z t) (yAt z t) p = 0 := by
  funext k
  have he := congrFun ht (t,.inr (.inr k))
  apply Eq.trans _ ((congrArg (fun u : ℂ => (p.1+p.2)*u) he).trans (mul_zero _))
  simp only [mulVec,dotProduct,pairD,scaling,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (Fin b))),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i,j,l⟩ _
  by_cases h : k = l <;>
    simp [rawJac,xAt,yAt,h,ite_mul,Finset.sum_ite_eq']
  ring

theorem scales_H (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0) (t : Fin r) (p : ℂ × ℂ) :
    pairH z T t *ᵥ scaling (xAt z t) (yAt z t) p = 0 := by
  funext l
  rcases l with i|j
  · have he := congrFun ht (t,.inl i)
    apply Eq.trans _ ((congrArg (fun u : ℂ => p.2*u) he).trans (mul_zero _))
    simp only [mulVec,dotProduct,pairH,scaling,LinearMap.coe_mk,AddHom.coe_mk,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,zero_mul,
      Finset.sum_const_zero,zero_add,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨l,m,n⟩ _
    by_cases h : i = l <;>
      simp [rawJac,yAt,h,ite_mul,Finset.sum_ite_eq']
    ring
  · have he := congrFun ht (t,.inr (.inl j))
    apply Eq.trans _ ((congrArg (fun u : ℂ => p.1*u) he).trans (mul_zero _))
    simp only [mulVec,dotProduct,pairH,scaling,LinearMap.coe_mk,AddHom.coe_mk,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,zero_mul,
      Finset.sum_const_zero,add_zero,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨l,m,n⟩ _
    by_cases h : j = m <;>
      simp [rawJac,xAt,h,ite_mul,Finset.sum_ite_eq']
    ring

/-- Affine version of the restricted radical. -/
def radical (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ) (t : Fin r) :
    Submodule ℂ (PairIndex a b → ℂ) where
  carrier := {u | pairD z T t *ᵥ u = 0 ∧
      ∀ η, pairD z T t *ᵥ η = 0 → η ⬝ᵥ (pairH z T t *ᵥ u) = 0}
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨by rw [mulVec_add,hu,hv,zero_add],fun η hη => by
      rw [mulVec_add,dotProduct_add,hu' η hη,hv' η hη,zero_add]⟩
  zero_mem' := ⟨mulVec_zero _,fun η _ => by rw [mulVec_zero,dotProduct_zero]⟩
  smul_mem' := by
    rintro d u ⟨hu,hu'⟩
    exact ⟨by rw [mulVec_smul,hu,smul_zero],fun η hη => by
      rw [mulVec_smul,dotProduct_smul,hu' η hη,smul_zero]⟩

theorem scales_in_radical (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0) (t : Fin r) :
    scales (xAt z t) (yAt z t) ≤ radical z T t := by
  rintro _ ⟨p,rfl⟩
  exact ⟨scales_D z T ht t p,fun η _ => by rw [scales_H z T ht t p,dotProduct_zero]⟩

#print axioms scales_two
#print axioms scales_in_radical
end
end RectangularH3.FortyEight.Mixed
