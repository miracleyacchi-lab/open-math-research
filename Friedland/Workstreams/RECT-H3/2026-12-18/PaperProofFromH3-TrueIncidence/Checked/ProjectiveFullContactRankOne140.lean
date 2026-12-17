import ProjectiveStoppedSolved140

/-! The stopped-marker realization using a rank-one infinitesimal
conormal. Every local compatibility condition follows from actual
contact and radial annihilation. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem pair_eval_read140 (f : Matrix ((A × B) × C) Unit K)
    (w : A × B → K) (e : C → K) :
    tensorEval139 f w e = ((conormalMatrix139 f) *ᵥ e) ⬝ᵥ w := by
  classical
  rw [dotProduct_comm]
  simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.transpose_apply,
    conormalMatrix139,Matrix.of_apply,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem literal_radical_mem_contact140
    (x : A → K) (y : B → K) (z : C → K) (f : Matrix ((A × B) × C) Unit K)
    (u : stoppedHorizontal140 (localD140 x y f))
    (hu : u ∈ LinearMap.ker (restrictedHessian140 (localD140 x y f) (localH140 f z))) :
    pairTangent139 x y u.val.1 u.val.2 ∈ actualPairContact139 x y z f := by
  refine ⟨u.val.1,u.val.2,rfl,?_,?_⟩
  · intro e
    rw [pair_eval_read140]
    change localD140 x y f e u=0
    exact (Submodule.mem_dualCoannihilator _).mp u.property _ (LinearMap.mem_range_self _ _)
  · intro etaA etaB htest
    let eta : stoppedHorizontal140 (localD140 x y f) :=
      ⟨(etaA,etaB), by
        apply (Submodule.mem_dualCoannihilator _).mpr
        intro l hl
        obtain ⟨e,rfl⟩ := hl
        have h := htest e
        rw [pair_eval_read140] at h
        exact h⟩
    have hg := DFunLike.congr_fun (LinearMap.mem_ker.mp hu) eta
    rw [pair_eval_read140]
    exact hg

def rankOneConormal140 (G : A × B → K) (l : C → K) :
    Matrix ((A × B) × C) Unit K := Matrix.of fun p _ => G p.1*l p.2

omit [Infinite K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem rankOneConormal_eval140 (G : A × B → K) (l e : C → K) :
    conormalMatrix139 (rankOneConormal140 G l) *ᵥ e = (l ⬝ᵥ e) • G := by
  funext p
  simp only [Matrix.mulVec, dotProduct,Pi.smul_apply,smul_eq_mul,conormalMatrix139,
    rankOneConormal140,Matrix.of_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem rankOneConormal_localD140 (x : A → K) (y : B → K)
    (G : A × B → K) (l e : C → K) (u : PairVel140 K A B) :
    localD140 x y (rankOneConormal140 G l) e u =
      (l ⬝ᵥ e) * (G ⬝ᵥ pairTangent139 x y u.1 u.2) := by
  change (conormalMatrix139 (rankOneConormal140 G l) *ᵥ e) ⬝ᵥ
    pairTangent139 x y u.1 u.2 = _
  rw [rankOneConormal_eval140,smul_dotProduct]
  rfl

theorem full_contact_rank_one_stopped140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (i : I)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (l e : C → K) (hsel : l ⬝ᵥ e=1) (hkill : l ⬝ᵥ z i=0)
    (he : (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ e=0)
    (G : A × B → K)
    (hRadial : ∀ j, (∑ a : A, ∑ b : B, x j a*y j b*G (a,b))=0)
    (hContact : ∀ j, ∀ w ∈ actualPairContact139 (x j) (y j) (z j) f, G ⬝ᵥ w=0) :
    markerTest140 (x i) (y i) *ᵥ G ∈
      LinearMap.range (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin := by
  classical
  let g := rankOneConormal140 G l
  have hr : ∀ j c, (∑ a:A, ∑ b:B, x j a*y j b*g ((a,b),c) ())=0 := by
    intro j c
    have hsum : (∑ a:A, ∑ b:B, x j a*y j b*g ((a,b),c) ()) =
        (∑ a:A, ∑ b:B, x j a*y j b*G (a,b))*l c := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [g,rankOneConormal140,Matrix.of_apply]
      ring
    rw [hsum,hRadial,zero_mul]
  have hC : ∀ j, ∀ u ∈ LinearMap.ker
      (restrictedHessian140 (localD140 (x j) (y j) f) (localH140 f (z j))),
      localD140 (x j) (y j) g (z j) u=0 := by
    intro j u hu
    rw [show localD140 (x j) (y j) g (z j) u =
        (l ⬝ᵥ z j) * (G ⬝ᵥ pairTangent139 (x j) (y j) u.val.1 u.val.2)
      from rankOneConormal_localD140 ..]
    rw [hContact j _ (literal_radical_mem_contact140 (x j) (y j) (z j) f u hu),mul_zero]
  have hStop : localD140 (x i) (y i) g (z i)=0 := by
    apply LinearMap.ext
    intro u
    rw [show localD140 (x i) (y i) g (z i) u =
        (l ⬝ᵥ z i) * (G ⬝ᵥ pairTangent139 (x i) (y i) u.1 u.2)
      from rankOneConormal_localD140 ..,hkill,zero_mul,LinearMap.zero_apply]
  have H := actual_solved_stopped_marker140 x y z f g i hRank hf hMark hr hC hStop e he
  rwa [← Matrix.mulVec_mulVec,show conormalMatrix139 g *ᵥ e=G from by
    rw [rankOneConormal_eval140,hsel,one_smul]] at H

#print axioms full_contact_rank_one_stopped140
end
end RectangularH3.Projective
