import ProjectiveKernelGate140

/-! Remove the two coordinate rescalings per marked tensor before extracting
a genuine moving contact direction from a defect. This uses actual raw
Jacobian relations and explicit radial/pair-chart assumptions. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def scalingVel140 (x : I → A → K) (y : I → B → K) (z : I → C → K) :
    ((I → K) × (I → K)) →ₗ[K] (I × Arms139 A B C → K) where
  toFun W p := match p with
    | (i,.inl a) => W.1 i*x i a
    | (i,.inr (.inl b)) => W.2 i*y i b
    | (i,.inr (.inr c)) => -(W.1 i+W.2 i)*z i c
  map_add' U V := by
    funext ⟨i,q⟩
    rcases q with q | (q|q) <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply] <;> ring
  map_smul' t U := by
    funext ⟨i,q⟩
    rcases q with q | (q|q) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] <;> ring

def relationPair140 (x : I → A → K) (y : I → B → K)
    (u : I × Arms139 A B C → K) (i : I) : A × B → K :=
  pairTangent139 (x i) (y i) (fun a => u (i,.inl a)) (fun b => u (i,.inr (.inl b)))

omit [Infinite K] [DecidableEq I] in
theorem actual_genuine_nonradial_relation140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (hDef : (actualJacobian139 x y z).rank + 2 * Fintype.card I <
      Fintype.card (I × Arms139 A B C))
    (hR : ∀ k : I → K, (∀ p : A × B, (∑ j, x j p.1*y j p.2*k j)=0) → k=0)
    (hPair : ∀ (i : I) (ua : A → K) (ub : B → K),
      pairTangent139 (x i) (y i) ua ub ∈ actualRadialSpan139 x y →
      ∃ α β : K, ua=α • x i ∧ ub=β • y i) :
    ∃ u : I × Arms139 A B C → K,
       (actualJacobian139 x y z).transpose *ᵥ u=0 ∧
       ∃ i : I, relationPair140 x y u i ∉ actualRadialSpan139 x y := by
  classical
  by_contra! h
  let J := (actualJacobian139 x y z).transpose.mulVecLin
  let G := scalingVel140 x y z
  have hIncl : LinearMap.ker J ≤ LinearMap.range G := by
    intro u hu
    have hzero : (actualJacobian139 x y z).transpose *ᵥ u=0 := LinearMap.mem_ker.mp hu
    have hscale (i : I) : ∃ α β : K,
        (fun a => u (i,.inl a))=α • x i ∧
        (fun b => u (i,.inr (.inl b)))=β • y i :=
      hPair i _ _ (h u hzero i)
    choose α β hx hy using hscale
    have hzc (c : C) (i : I) :
        u (i,.inr (.inr c)) = -(α i+β i)*z i c := by
      have hg := hR (fun j => (α j+β j)*z j c + u (j,.inr (.inr c))) (by
        intro p
        have hz := congrFun hzero (p,c)
        rw [actualJacobianOut139] at hz
        rw [← show (0:((A × B) × C)→K) (p,c)=0 from rfl,← hz]
        apply Finset.sum_congr rfl
        intro j _
        have hA := congrFun (hx j) p.1
        have hB := congrFun (hy j) p.2
        change u (j,.inl p.1)=α j*x j p.1 at hA
        change u (j,.inr (.inl p.2))=β j*y j p.2 at hB
        rw [hA,hB]
        ring)
      have hz := congrFun hg i
      change (α i+β i)*z i c + u (i,.inr (.inr c))=0 at hz
      calc
        u (i,.inr (.inr c)) = ((α i+β i)*z i c + u (i,.inr (.inr c))) - (α i+β i)*z i c := by ring
        _ = -(α i+β i)*z i c := by rw [hz]; ring
    refine ⟨(α,β),?_⟩
    funext ⟨i,q⟩
    rcases q with q | (q|q)
    · exact (congrFun (hx i) q).symm
    · exact (congrFun (hy i) q).symm
    · exact (hzc q i).symm
  have hr := LinearMap.finrank_range_le G
  have hk := Submodule.finrank_mono hIncl
  have hd := J.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at hr
  change (actualJacobian139 x y z).transpose.rank + finrank K (LinearMap.ker J) =
    finrank K (I × Arms139 A B C → K) at hd
  rw [Matrix.rank_transpose,Module.finrank_fintype_fun_eq_card] at hd
  omega

theorem actual_nonradial_contact_of_defect140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (hf : actualJacobian139 x y z*f=0)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hSupp : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (hDef : (actualJacobian139 x y z).rank + 2 * Fintype.card I <
      Fintype.card (I × Arms139 A B C))
    (hR : ∀ k : I → K, (∀ p : A × B, (∑ j, x j p.1*y j p.2*k j)=0) → k=0)
    (hPair : ∀ (i : I) (ua : A → K) (ub : B → K),
      pairTangent139 (x i) (y i) ua ub ∈ actualRadialSpan139 x y →
      ∃ α β : K, ua=α • x i ∧ ub=β • y i) :
    ∃ i : I, ∃ w ∈ actualPairContact139 (x i) (y i) (z i) f,
       w ∉ actualRadialSpan139 x y := by
  classical
  obtain ⟨u,hu,i,hi⟩ := actual_genuine_nonradial_relation140 x y z hDef hR hPair
  have hContact := actual_moving_pair_contact139 x y z f hf hRank hSupp
    0 0 u (by simp) (by simp) (by rw [hu]; funext q; simp)
  exact ⟨i,relationPair140 x y u i,⟨(fun a => u (i,.inl a)),
    (fun b => u (i,.inr (.inl b))),rfl,hContact.1 i,hContact.2 i⟩,hi⟩

#print axioms actual_genuine_nonradial_relation140
#print axioms actual_nonradial_contact_of_defect140
end
end RectangularH3.Projective
