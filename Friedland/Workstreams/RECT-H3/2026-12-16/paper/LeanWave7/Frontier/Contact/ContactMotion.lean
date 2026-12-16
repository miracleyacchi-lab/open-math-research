import ContactFixedCut

/-! Infinitesimal recovery in CROSS_COST §3. A first-order movement of
S is represented by a lift D modulo endomorphisms with image in S.
For each marked intersection its normal derivative is tangent to T_i.
This is the differential information not implied merely by pointwise
injectivity of an arbitrary map of parameter sets. -/

namespace RectangularH3.Contact
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {I : Type*} [Fintype I]

theorem recover_contact_motion (π : V →ₗ[K] W) (S : Submodule K V)
    (T : I → Submodule K V) (D : V →ₗ[K] V)
    (hs : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (hi : ∀ i, Function.Injective (π.comp (S ⊔ T i).subtype))
    (ht : ∀ i, S ⊓ T i ≤ (S ⊔ T i).comap D)
    (hz : S ≤ (S.map π).comap (π.comp D)) :
    S ≤ S.comap D := by
  conv_lhs => rw [← hs]
  apply Finset.sup_le
  intro i _ x hx
  obtain ⟨y,hy,he⟩ : ∃ y ∈ S, π y = π (D x) := hz hx.1
  have hy' : y ∈ S ⊔ T i := (show S ≤ S ⊔ T i from le_sup_left) hy
  have hx' : D x ∈ S ⊔ T i := ht i hx
  have hxy := hi i (show (π.comp (S ⊔ T i).subtype) ⟨y,hy'⟩ =
    (π.comp (S ⊔ T i).subtype) ⟨D x,hx'⟩ from he)
  change D x ∈ S
  have he' : y = D x := congrArg Subtype.val hxy
  exact he' ▸ hy

/-- At the level of genuine linearized motions, projection does not lose
rank: the two tangent maps into normal spaces have equal kernels. -/
theorem contact_motion_eq_ker {P : Type*} [AddCommGroup P] [Module K P]
    (π : V →ₗ[K] W) (S : Submodule K V) (T : I → Submodule K V)
    (D : P →ₗ[K] (V →ₗ[K] V))
    (M : P →ₗ[K] (S →ₗ[K] V ⧸ S))
    (N : P →ₗ[K] (S →ₗ[K] W ⧸ S.map π))
    (hM : ∀ p x, M p x = S.mkQ (D p x))
    (hN : ∀ p x, N p x = (S.map π).mkQ (π (D p x)))
    (hs : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (hi : ∀ i, Function.Injective (π.comp (S ⊔ T i).subtype))
    (ht : ∀ p i, S ⊓ T i ≤ (S ⊔ T i).comap (D p)) :
    LinearMap.ker M = LinearMap.ker N := by
  ext p
  constructor
  · intro hp
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    rw [hN]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨D p x, ?_, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change S.mkQ (D p x) = 0
    rw [← hM]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hp) x
  · intro hp
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    rw [hM]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    have hS : S ≤ (S.map π).comap (π.comp (D p)) := by
      intro y hy
      change π (D p y) ∈ S.map π
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (S.map π).mkQ (π (D p y)) = 0
      rw [← hN p ⟨y,hy⟩]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hp) ⟨y,hy⟩
    exact recover_contact_motion π S T (D p) hs hi (ht p) hS x.property

#print axioms contact_motion_eq_ker

omit [Fintype I] in
/-- First-order lift criterion. The derivative of a section through
x in a moving intersection is in the fixed T_i; the difference from
the chosen graph derivative lies in S. -/
theorem contact_section_lifts (S : Submodule K V) (T : I → Submodule K V)
    (D : V →ₗ[K] V)
    (h : ∀ i x, x ∈ S ⊓ T i → ∃ y ∈ T i, y - D x ∈ S) :
    ∀ i, S ⊓ T i ≤ (S ⊔ T i).comap D := by
  intro i x hx
  obtain ⟨y,hy,he⟩ := h i x hx
  have hsum := (S ⊔ T i).sub_mem
      ((show T i ≤ S ⊔ T i from le_sup_right) hy)
      ((show S ≤ S ⊔ T i from le_sup_left) he)
  simpa using hsum

open Module in
theorem contact_motion_rank_transfer {P : Type*} [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] (π : V →ₗ[K] W) (S : Submodule K V)
    (T : I → Submodule K V) (D : P →ₗ[K] (V →ₗ[K] V))
    (M : P →ₗ[K] (S →ₗ[K] V ⧸ S))
    (N : P →ₗ[K] (S →ₗ[K] W ⧸ S.map π))
    (hM : ∀ p x, M p x = S.mkQ (D p x))
    (hN : ∀ p x, N p x = (S.map π).mkQ (π (D p x)))
    (hs : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (hi : ∀ i, Function.Injective (π.comp (S ⊔ T i).subtype))
    (hSec : ∀ p i x, x ∈ S ⊓ T i → ∃ y ∈ T i, y - D p x ∈ S)
    (C : ℕ) (hC : C ≤ finrank K (LinearMap.range M)) :
    C ≤ finrank K (LinearMap.range N) := by
  have hker := contact_motion_eq_ker π S T D M N hM hN hs hi
    (fun p => contact_section_lifts S T (D p) (hSec p))
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := P) (V₂ := S →ₗ[K] V ⧸ S) M
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := P) (V₂ := S →ₗ[K] W ⧸ S.map π) N
  rw [hker] at h1
  exact (Nat.add_right_cancel (h1.trans h2.symm)) ▸ hC

#print axioms contact_motion_rank_transfer

/-- Actual quotient tangent map of a lifted graph derivative. -/
def projectedGraphDerivative {P : Type*} [AddCommGroup P] [Module K P]
    (π : V →ₗ[K] W) (S : Submodule K V)
    (D : P →ₗ[K] (V →ₗ[K] V)) :
    P →ₗ[K] (S →ₗ[K] W ⧸ S.map π) where
  toFun p := ((S.map π).mkQ.comp π).comp ((D p).comp S.subtype)
  map_add' p q := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    simp

def graphDerivative {P : Type*} [AddCommGroup P] [Module K P]
    (S : Submodule K V) (D : P →ₗ[K] (V →ₗ[K] V)) :
    P →ₗ[K] (S →ₗ[K] V ⧸ S) where
  toFun p := S.mkQ.comp ((D p).comp S.subtype)
  map_add' p q := by
    apply LinearMap.ext
    intro x
    simp
  map_smul' a p := by
    apply LinearMap.ext
    intro x
    simp

open Module in
theorem projectedGraph_rank_eq {P : Type*} [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] (π : V →ₗ[K] W) (S : Submodule K V)
    (T : I → Submodule K V) (D : P →ₗ[K] (V →ₗ[K] V))
    (hs : Finset.univ.sup (fun i => S ⊓ T i) = S)
    (hi : ∀ i, Function.Injective (π.comp (S ⊔ T i).subtype))
    (hSec : ∀ p i x, x ∈ S ⊓ T i → ∃ y ∈ T i, y - D p x ∈ S) :
    finrank K (LinearMap.range (graphDerivative S D)) =
      finrank K (LinearMap.range (projectedGraphDerivative π S D)) := by
  let M := graphDerivative S D
  let N := projectedGraphDerivative π S D
  have hker := contact_motion_eq_ker π S T D M N (fun _ _ => rfl) (fun _ _ => rfl) hs hi
    (fun p => contact_section_lifts S T (D p) (hSec p))
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := P) (V₂ := S →ₗ[K] V ⧸ S) M
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (K := K) (V := P) (V₂ := S →ₗ[K] W ⧸ S.map π) N
  rw [hker] at h1
  exact Nat.add_right_cancel (h1.trans h2.symm)

#print axioms projectedGraph_rank_eq
end RectangularH3.Contact
