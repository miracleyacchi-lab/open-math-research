import ProjectiveActualFirstOrder140
import ProjectiveStoppedHessian140

/-! Construct the marked pair and third velocities against an admissible
change of the conormal. Its admissibility is exactly that the change kills
the radials and that its local right-hand sides kill the real contact
radicals, with one zero right-hand side at the distinguished marker. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev PairVel140 (K A B : Type*) := (A → K) × (B → K)

def pairTangentLinear140 (x : A → K) (y : B → K) : PairVel140 K A B →ₗ[K] (A × B → K) where
  toFun u := pairTangent139 x y u.1 u.2
  map_add' u v := by
    funext p
    simp only [pairTangent139, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c u := by
    funext p
    simp only [pairTangent139, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

def hessianPairLinear140 (u : PairVel140 K A B) : PairVel140 K A B →ₗ[K] (A × B → K) where
  toFun v p := v.1 p.1 * u.2 p.2 + u.1 p.1 * v.2 p.2
  map_add' v w := by
    funext p
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c v := by
    funext p
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,RingHom.id_apply]
    ring

def pairSupportTest140 (f : Matrix ((A × B) × C) Unit K) :
    (C → K) →ₗ[K] Module.Dual K (A × B → K) where
  toFun e := dotDual139 ((conormalMatrix139 f) *ᵥ e)
  map_add' v w := by
    apply LinearMap.ext
    intro p
    change ((conormalMatrix139 f) *ᵥ (v+w)) ⬝ᵥ p =
      ((conormalMatrix139 f) *ᵥ v) ⬝ᵥ p + ((conormalMatrix139 f) *ᵥ w) ⬝ᵥ p
    rw [Matrix.mulVec_add, add_dotProduct]
  map_smul' c v := by
    apply LinearMap.ext
    intro p
    change ((conormalMatrix139 f) *ᵥ (c • v)) ⬝ᵥ p =
      c • (((conormalMatrix139 f) *ᵥ v) ⬝ᵥ p)
    rw [Matrix.mulVec_smul,smul_dotProduct]

def localD140 (x : A → K) (y : B → K) (f : Matrix ((A × B) × C) Unit K) :
    (C → K) →ₗ[K] Module.Dual K (PairVel140 K A B) :=
  (pairTangentLinear140 x y).dualMap.comp (pairSupportTest140 f)

def localH140 (f : Matrix ((A × B) × C) Unit K) (z : C → K) :
    PairVel140 K A B →ₗ[K] Module.Dual K (PairVel140 K A B) where
  toFun u := (pairSupportTest140 f z).comp (hessianPairLinear140 u)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change pairSupportTest140 f z (hessianPairLinear140 (u+v) w) =
      pairSupportTest140 f z (hessianPairLinear140 u w) +
        pairSupportTest140 f z (hessianPairLinear140 v w)
    rw [← (pairSupportTest140 f z).map_add]
    congr 1
    funext p
    simp only [hessianPairLinear140, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change pairSupportTest140 f z (hessianPairLinear140 (c • u) w) =
      c • pairSupportTest140 f z (hessianPairLinear140 u w)
    rw [← (pairSupportTest140 f z).map_smul]
    congr 1
    funext p
    simp only [hessianPairLinear140,LinearMap.coe_mk,AddHom.coe_mk,
      Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    ring

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem localH_symm140 (f : Matrix ((A × B) × C) Unit K) (z : C → K) :
    ∀ u v : PairVel140 K A B, localH140 f z u v = localH140 f z v u := by
  intro u v
  change pairSupportTest140 f z (hessianPairLinear140 u v) =
    pairSupportTest140 f z (hessianPairLinear140 v u)
  congr 1
  funext p
  change v.1 p.1*u.2 p.2+u.1 p.1*v.2 p.2 = u.1 p.1*v.2 p.2+v.1 p.1*u.2 p.2
  exact add_comm _ _

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem localD_radial_read140 (x : A → K) (y : B → K)
    (f : Matrix ((A × B) × C) Unit K) (u : PairVel140 K A B) (c : C)
    [DecidableEq C] :
    localD140 x y f (Pi.single c 1) u =
      ∑ a : A, ∑ b : B, (u.1 a*y b+x a*u.2 b)*f ((a,b),c) () := by
  classical
  change ((conormalMatrix139 f) *ᵥ Pi.single c 1) ⬝ᵥ pairTangent139 x y u.1 u.2 = _
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, pairTangent139,
    conormalMatrix139,Matrix.of_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

omit [Infinite K] [DecidableEq B] [DecidableEq C] in
private theorem local_first_a_read140 (x : A → K) (y : B → K)
    (f : Matrix ((A × B) × C) Unit K) (z : C → K)
    (u : PairVel140 K A B) (v : C → K) (a : A) :
    (localH140 f z u + localD140 x y f v) (Pi.single a 1,0) =
      ∑ b : B, ∑ c : C, (u.2 b*z c+y b*v c)*f ((a,b),c) () := by
  classical
  change ((conormalMatrix139 f) *ᵥ z) ⬝ᵥ
      (fun p : A × B => ((Pi.single a (1:K)) : A → K) p.1 * u.2 p.2 + u.1 p.1 * (0: B → K) p.2) +
     ((conormalMatrix139 f) *ᵥ v) ⬝ᵥ pairTangent139 x y (Pi.single a 1) 0 = _
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, pairTangent139,
    conormalMatrix139,Matrix.of_apply,Pi.single_apply,Pi.zero_apply,mul_ite,ite_mul,
    one_mul,mul_zero,zero_mul,add_zero,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single a]
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [if_pos trivial]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  · intro j _ hj
    simp [hj]
  · simp

omit [Infinite K] [DecidableEq A] [DecidableEq C] in
private theorem local_first_b_read140 (x : A → K) (y : B → K)
    (f : Matrix ((A × B) × C) Unit K) (z : C → K)
    (u : PairVel140 K A B) (v : C → K) (b : B) :
    (localH140 f z u + localD140 x y f v) (0,Pi.single b 1) =
      ∑ a : A, ∑ c : C, (u.1 a*z c+x a*v c)*f ((a,b),c) () := by
  classical
  change ((conormalMatrix139 f) *ᵥ z) ⬝ᵥ
      (fun p : A × B => (0:A→K) p.1 * u.2 p.2 + u.1 p.1 * ((Pi.single b (1:K)) : B → K) p.2) +
     ((conormalMatrix139 f) *ᵥ v) ⬝ᵥ pairTangent139 x y 0 (Pi.single b 1) = _
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pairTangent139,
    conormalMatrix139,Matrix.of_apply,Pi.single_apply,Pi.zero_apply,mul_ite,mul_one,
    mul_zero,zero_mul,zero_add,Finset.sum_ite_eq',Finset.mem_univ,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [if_pos trivial]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Infinite K] [Fintype I] in
theorem actual_solve_stopped_first_order140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f g : Matrix ((A × B) × C) Unit K) (i : I)
    (hRadial : ∀ j c, (∑ a : A, ∑ b : B, x j a*y j b*g ((a,b),c) ()) = 0)
    (hContact : ∀ j, ∀ u ∈ LinearMap.ker
      (restrictedHessian140 (localD140 (x j) (y j) f) (localH140 f (z j))),
      localD140 (x j) (y j) g (z j) u = 0)
    (hStop : localD140 (x i) (y i) g (z i)=0) :
    ∃ (dx : I → A → K) (dy : I → B → K) (dz : I → C → K),
      dx i=0 ∧ dy i=0 ∧ actualFirstOrderEquations140 x dx y dy z dz f g := by
  classical
  have hvel (j : I) : ∃ u : stoppedHorizontal140 (localD140 (x j) (y j) f),
      ∃ v : C → K, localH140 f (z j) u + localD140 (x j) (y j) f v =
          -localD140 (x j) (y j) g (z j) ∧ (j=i → u=0 ∧ v=0) := by
    by_cases hj : j=i
    · subst j
      refine ⟨0,0,?_,fun _ => ⟨rfl,rfl⟩⟩
      simp [hStop]
    · obtain ⟨u,v,h⟩ := stopped_hessian_velocity_solve140 (localD140 (x j) (y j) f)
        (localH140 f (z j)) (localH_symm140 f _) (-localD140 (x j) (y j) g (z j))
        (fun t ht => by simp [hContact j t ht])
      exact ⟨u,v,h,fun h => False.elim (hj h)⟩
  choose u v huv hzero using hvel
  refine ⟨fun j => (u j).val.1,fun j => (u j).val.2,v,?_,?_,?_⟩
  · change (u i).val.1=0
    rw [(hzero i rfl).1]
    rfl
  · change (u i).val.2=0
    rw [(hzero i rfl).1]
    rfl
  · refine ⟨?_,?_,?_⟩
    · intro j a
      have hh := DFunLike.congr_fun (huv j) ((Pi.single a 1,0):PairVel140 K A B)
      rw [local_first_a_read140,LinearMap.neg_apply] at hh
      have hg := local_first_a_read140 (x j) (y j) g (z j) 0 (z j) a
      simp only [map_zero,zero_add,Prod.snd_zero,Pi.zero_apply,zero_mul] at hg
      rw [hg] at hh
      simp only [Finset.sum_add_distrib]
      rw [hh]
      simp
    · intro j b
      have hh := DFunLike.congr_fun (huv j) ((0,Pi.single b 1):PairVel140 K A B)
      rw [local_first_b_read140,LinearMap.neg_apply] at hh
      have hg := local_first_b_read140 (x j) (y j) g (z j) 0 (z j) b
      simp only [map_zero,zero_add,Prod.fst_zero,Pi.zero_apply,zero_mul] at hg
      rw [hg] at hh
      simp only [Finset.sum_add_distrib]
      rw [hh]
      simp
    · intro j c
      have hh : localD140 (x j) (y j) f (Pi.single c 1) (u j) = 0 := by
        apply (Submodule.mem_dualCoannihilator _).mp (u j).property
        exact LinearMap.mem_range_self _ _
      rw [localD_radial_read140] at hh
      simp only [Finset.sum_add_distrib]
      rw [hh,hRadial,zero_add]

#print axioms actual_solve_stopped_first_order140
end
end RectangularH3.Projective
