import SmallWideCoreModularKernel157

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
noncomputable section

def unselectedCore157 {K : Type*} [Mul K] {p k n R : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K) :
    Matrix (Unselected149 p k × Fin n) (Fin R) K :=
  fun iu l => x l iu.1.val * y l iu.2

theorem liftKernelColumns_mulVec157 {K : Type*} [Semiring K] {R s Q : ℕ}
    (J : Matrix (Fin R) (Fin s) K) (u : Fin s × Fin Q → K) (l : Fin R) (d : Fin Q) :
    (liftKernelColumns151 J).mulVec u (l,d) = J.mulVec (fun j => u (j,d)) l := by
  simp only [Matrix.mulVec,dotProduct,liftKernelColumns151,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single d]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- Generic structural reduction: after checking the smaller Laurent-free
J⊗I certificate, the big entire raw coefficient map is injective. -/
theorem raw_ordered_injective157 {K : Type*} [Field K] {p k n m R s G : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K)
    (F : Fin p → Fin m → Fin G → K) (extra : Fin R → Fin p → Fin G → K)
    (J : Matrix (Fin R) (Fin s) K)
    (hJ : ∀ v ∈ LinearMap.ker (unselectedCore157 (k := k) x y).mulVecLin,
      ∃ u, J.mulVec u = v)
    (hI : Function.Injective (coreOrderedMatrix151 (k := k) x y F extra *
      liftKernelColumns151 J).mulVec) :
    Function.Injective (coreOrderedMatrix151 (k := k) x y F extra).mulVec := by
  classical
  change Function.Injective (coreOrderedMatrix151 (k := k) x y F extra).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change (coreOrderedMatrix151 (k := k) x y F extra).mulVec v = 0 at hv
  have hV (d : Fin G) : (fun l => v (l,d)) ∈
      LinearMap.ker (unselectedCore157 (k := k) x y).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext iu
    obtain ⟨i,u⟩ := iu
    have he := congrFun hv (Sum.inl (i,u,d))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,coreOrderedMatrix151,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply] at he
    exact he
  choose C hC using fun d => hJ _ (hV d)
  let u : Fin s × Fin G → K := fun a => C a.2 a.1
  have he : (liftKernelColumns151 J).mulVec u = v := by
    funext a
    obtain ⟨l,d⟩ := a
    rw [liftKernelColumns_mulVec157]
    exact congrFun (hC d) l
  have hz := hv
  rw [← he,Matrix.mulVec_mulVec] at hz
  have hu : u = 0 := hI (hz.trans (Matrix.mulVec_zero _).symm)
  rw [hu,Matrix.mulVec_zero] at he
  exact he.symm

theorem modular_reduced_lifts_raw157 {r p k n m R T s G : ℕ} [Fact r.Prime]
    (x : Fin R → Fin p → ℤ) (y : Fin R → Fin n → ℤ)
    (D : Matrix (Fin T) (Fin p × Fin m) ℤ) (e : (Fin p × Fin m) ≃ Fin T ⊕ Fin G)
    (F : Matrix (Fin p × Fin m) (Fin G) (ZMod r))
    (hP : (pivotLeft (D.map (Int.castRingHom (ZMod r))) e).det ≠ 0)
    (hF : D.map (Int.castRingHom (ZMod r)) * F = 0)
    (J : Matrix (Fin R) (Fin s) (ZMod r))
    (hJ : ∀ v ∈ LinearMap.ker
      (unselectedCore157 (k := k) (fun l i => (x l i : ZMod r)) (fun l j => (y l j : ZMod r))).mulVecLin,
      ∃ u, J.mulVec u = v)
    (extra : (Fin p × Fin m → Fin G → ℤ) → Fin R → Fin p → Fin G → ℤ)
    (hR : ∀ F₀ : Matrix (Fin p × Fin m) (Fin G) ℤ,
      F₀.map (Int.castRingHom (ZMod r)) = F →
      Function.Injective (coreOrderedMatrix151 (k := k) (fun l i => (x l i : ZMod r))
        (fun l j => (y l j : ZMod r)) (fun i j d => F (i,j) d)
        (fun l i d => (extra F₀ l i d : ZMod r)) * liftKernelColumns151 J).mulVec) :
    ∃ F₀ : Matrix (Fin p × Fin m) (Fin G) ℤ, D * F₀ = 0 ∧
      F₀.map (Int.castRingHom (ZMod r)) = F ∧
      Function.Injective ((coreOrderedMatrix151 (k := k) x y
        (fun i j d => F₀ (i,j) d) (extra F₀)).map (Int.castRingHom ℂ)).mulVec := by
  classical
  obtain ⟨F₀,h₀,hmap⟩ := lift_modular_core_frame157 D e hP F hF
  refine ⟨F₀,h₀,hmap,?_⟩
  apply int_injective_of_mod_injective157 (r := r)
  have he (i : Fin p) (j : Fin m) (d : Fin G) : (F₀ (i,j) d : ZMod r) = F (i,j) d :=
    congrFun (congrFun hmap (i,j)) d
  rw [coreOrderedMatrix_map151]
  simp_rw [show ∀ z : ℤ, Int.castRingHom (ZMod r) z = (z : ZMod r) from fun _ => rfl,he]
  exact raw_ordered_injective157 _ _ _ _ J hJ (hR F₀ hmap)

#print axioms raw_ordered_injective157
#print axioms modular_reduced_lifts_raw157
end
end RectangularH3.FortyEight.SmallWide
