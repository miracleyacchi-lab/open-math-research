import CoreFanContactHessian340
import CoreFanNonfullFlag340
import CoreFanContactLegacy340
import CoreFanDefectSlice315

/-! Identify the actual nonfull Gram-support contact flag for the literal
maximal-defect tuple, rather than a flag for a replacement contact plane. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module ContactMotion340 RectangularH3.Contact
noncomputable section

theorem fan_actual_nonfull_contact340 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ
      (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank)
    (hp : (slices293 (fun i => eval x (f i))).rank < c) :
    extendedContact308 e f x = ker (slices293 (fun i => eval x (f i))).transpose.mulVecLin := by
  let u := x ∘ e
  let m := literalMarkOf294 u
  let g : Fiber293 a b c → ℂ := fun i => eval x (f i)
  let F : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ := fun p => C (g p)
  let M : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => g p
  let G := slices293 g
  have hJ (n : Mark293 a b c r) : actualJacobian139 n.x n.y n.z = literalJac293 n := by
    apply Matrix.ext
    rintro ⟨i,s⟩ ⟨⟨j,k⟩,l⟩
    rcases s with s | (s|s) <;> simp [actualJacobian139,literalJac293]
  have hM : conormalMatrix139 M = G := rfl
  have hMat (n : Mark293 a b c r) (A : Matrix (Fiber293 a b c) Unit ℂ) :
      actualJacobian139 n.x n.y n.z * A = 0 ↔ literalJac293 n *ᵥ (fun p => A p ()) = 0 := by
    rw [hJ]
    constructor
    · intro h
      funext i
      exact congrFun (congrFun h i) ()
    · intro h
      ext i j
      cases j
      exact congrFun h i
  have hP := actual_nonfull_contact_span139 m.x m.y m.z M ((hMat _ _).mpr hf)
    (fun x' y' z' => by
      rw [hJ ⟨x',y',z'⟩,hJ m]
      exact hRank ⟨x',y',z'⟩)
    (fun x' y' z' A hJ' hA => by
      rw [hJ ⟨x',y',z'⟩,hJ m] at hJ'
      exact hSupp ⟨x',y',z'⟩ (fun p => A p ()) hJ' ((hMat _ _).mp hA))
    (by rw [hM,Fintype.card_fin]; exact hp)
  have hEval (w : Fin a × Fin b → ℂ) (t : Fin c → ℂ) :
      tensorEval139 M w t = (G.transpose *ᵥ w) ⬝ᵥ t := by
    classical
    rw [dotProduct_comm (G.transpose *ᵥ w) t, Matrix.dotProduct_transpose_mulVec]
    simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.mulVec,
      G,slices293,M,Matrix.transpose_apply,Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have htest (i : Fin r) :
      (contactTests300 i F).map (eval u) = G.transpose * (pairPoly300 i).map (eval u) := by
    rw [contactTests300,Matrix.map_mul]
    congr 1
    ext j p
    simp [G,slices293,F]
  have hT (i : Fin r) (w : PairArm300 a b → ℂ) :
      (pairPoly300 (c:=c) i).map (eval u) *ᵥ w =
        pairTangent139 (m.x i) (m.y i) (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    funext p
    rw [pair_tangent_eval300]
    rfl
  apply le_antisymm (fan_actual_contact_support322 e f x hf)
  intro w hw
  have hW : w ∈ pairSupportPerp139 M := by
    intro t
    change w ⬝ᵥ (conormalMatrix139 M *ᵥ t) = 0
    rw [hM, ← Matrix.dotProduct_transpose_mulVec G t w, dotProduct_comm t]
    rw [show G.transpose *ᵥ w = 0 from LinearMap.mem_ker.mp hw,zero_dotProduct]
  have hMem : w ∈ actualPairContactSum139 m.x m.y m.z M ⊔ actualRadialSpan139 m.x m.y := by
    rwa [hP]
  apply (show actualPairContactSum139 m.x m.y m.z M ⊔ actualRadialSpan139 m.x m.y ≤
      extendedContact308 e f x from ?_) hMem
  apply sup_le
  · apply Submodule.span_le.mpr
    intro t ht
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
    obtain ⟨ua,ub,rfl,hB,hH⟩ := hi
    let v : PairArm300 a b → ℂ := Sum.elim ua ub
    have ht' : (pairPoly300 (c:=c) i).map (eval u) *ᵥ v =
        pairTangent139 (m.x i) (m.y i) ua ub := hT i v
    rw [← ht']
    apply actual_border_radical_mem340
    · rw [htest,← Matrix.mulVec_mulVec,ht']
      funext j
      have hh := hB (Pi.single j 1)
      rwa [hEval,dotProduct_single,mul_one] at hh
    · intro z hz
      rw [htest,← Matrix.mulVec_mulVec,hT] at hz
      specialize hH (z ∘ Sum.inl) (z ∘ Sum.inr)
        (fun k => by rw [hEval,hz,zero_dotProduct])
      rw [actual_hessian_eval340]
      simpa only [tensorEval139,dotProduct,Matrix.col,Fintype.sum_prod_type,pairTangent139,
        M,Matrix.transpose_apply,Matrix.of_apply,Function.comp_apply,v,Sum.elim_inl,Sum.elim_inr,
        m,literalMarkOf294,u,g] using hH
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change literalRadial302 u i ∈ actualContactSum302 F u
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)



/-- On the already chosen generic Gram-defect chart, the exact nonfull
flag conclusion is unconditional in the nonfull branch. -/
theorem fan_defect_nonfull_flag_open340 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (h : ¬ ComplexSpan a b c r) (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (e ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let G := slices293 (fun i => eval x (fanRawWord307 e i))
      let S := extendedContact308 Sum.inl (fanRawWord307 e) x
      G.rank < c →
        range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin) =
          S.dualAnnihilator) := by
  refine (fan_defect_slice_max_open315 h e hR hSeed).mono ?_
  intro x ⟨hf,hRank,hSupp⟩
  dsimp only
  intro hp
  rw [eval_literalJac294] at hf
  exact fan_actual_support_eq_flag340 Sum.inl _ x
    (fan_actual_nonfull_contact340 Sum.inl _ x hf hRank hSupp hp)

#print axioms fan_defect_nonfull_flag_open340
#print axioms fan_actual_nonfull_contact340
end
end RectangularH3.FortyEight.SmallWide
