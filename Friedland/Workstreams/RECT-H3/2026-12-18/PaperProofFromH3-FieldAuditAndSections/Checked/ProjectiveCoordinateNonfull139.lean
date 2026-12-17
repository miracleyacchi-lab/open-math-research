import ProjectiveMovingPairDerivative139

/-! Finite coordinate double annihilator for the literal raw Jacobian.
This is the bridge from maximal conormal support to an actual raw lift
of every decomposable tensor w ⊗ e appearing in the contact proof. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I V C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype V] [Fintype C]

def dotDual139 {J : Type*} [Fintype J] (v : J → K) : Module.Dual K (J → K) where
  toFun w := v ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c w := by
    exact dotProduct_smul _ _ _

omit [Infinite K] in
private theorem dotDual_injective139 {J : Type*} [Fintype J] :
    Function.Injective (dotDual139 (K:=K) (J:=J)) := by
  classical
  intro x y h
  funext i
  have H := DFunLike.congr_fun h (Pi.single i (1:K))
  change x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 at H
  simpa [dotProduct,Pi.single_apply, mul_ite] using H

omit [Infinite K] in
private theorem dotDual_surjective139 {J : Type*} [Fintype J] :
    Function.Surjective (dotDual139 (K:=K) (J:=J)) := by
  classical
  intro g
  refine ⟨fun j => g (Pi.single j (1:K)), ?_⟩
  apply LinearMap.ext
  intro v
  change (fun j => g (Pi.single j (1:K))) ⬝ᵥ v = g v
  have hv : ∑ i, v i • Pi.single i (1:K) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv, map_sum]
  simp only [map_smul,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] in
private theorem raw_range_of_orthogonal139 {J : Type*} [Fintype J]
    (A : Matrix I J K) (v : J → K)
    (hv : ∀ g, A *ᵥ g = 0 → v ⬝ᵥ g = 0) :
    ∃ u : I → K, A.transpose *ᵥ u = v := by
  classical
  have hd : dotDual139 v ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    exact hv x (LinearMap.mem_ker.mp hx)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hd
  obtain ⟨φ,hφ⟩ := hd
  obtain ⟨u,hu⟩ := dotDual_surjective139 φ
  refine ⟨u,dotDual_injective139 ?_⟩
  rw [← hφ, ← hu]
  apply LinearMap.ext
  intro g
  change (A.transpose *ᵥ u) ⬝ᵥ g = u ⬝ᵥ (A *ᵥ g)
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, A i j*u i)=(∑i, u i*A i j)
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem coordinate_nonfull_lift139
    (A : Matrix I (V × C) K) (f : Matrix (V × C) Unit K)
    (hf : A*f=0)
    (hMax : ∀ g : Matrix (V × C) Unit K, A*g=0 →
            (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (w : V → K) (e : C → K)
    (he : (conormalMatrix139 f) *ᵥ e = 0)
    (hw : ∀ v : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ v) = 0) :
    ∃ u : I → K, A.transpose *ᵥ u = fun j : V × C => w j.1*e j.2 := by
  classical
  apply raw_range_of_orthogonal139
  intro g hg
  let G : Matrix (V × C) Unit K := Matrix.of fun j _ => g j
  have hG : A*G=0 := by
    ext i j
    cases j
    exact congrFun hg i
  let T := conormalMatrix139 f
  let S := conormalMatrix139 G
  have hLine (t : K) : (T+t • S).mulVecLin = T.mulVecLin+t • S.mulVecLin := by
    apply LinearMap.ext
    intro v
    simp
  have hR (t : K) : finrank K (range (T.mulVecLin+t • S.mulVecLin)) ≤
      finrank K (range T.mulVecLin) := by
    rw [← hLine, ← Matrix.rank, ← Matrix.rank]
    change (conormalMatrix139 (f+t • G)).rank ≤ T.rank
    apply hMax
    simp [Matrix.mul_add, Matrix.mul_smul,hf,hG]
  obtain ⟨v,hv⟩ := maximal_line_kernel_into_support133 T.mulVecLin S.mulVecLin hR
      (LinearMap.mem_ker.mpr he)
  have hv' : T *ᵥ v=S *ᵥ e := hv
  have hh : w ⬝ᵥ (S *ᵥ e)=0 := by rw [← hv']; exact hw v
  convert hh using 1
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,
    S, conormalMatrix139,Matrix.of_apply,G]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms coordinate_nonfull_lift139
end
end RectangularH3.Projective
