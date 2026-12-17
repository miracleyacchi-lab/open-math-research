import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# FORTYEIGHT §2: adjoining genuine singleton tangents to a full-plane batch.

All entries are in the original matrix space in the order used by
`Radial25` and `pairMap28`.  The two tests for each singleton are on
the same relation.  In particular the quotient gains its new radial
generators at the same time as the new tangents.  The old full batch
can be the output of `sym_joint31` after fixing its ambient point.
-/

namespace RectangularH3.FortyEight.Mixed
open Submodule
noncomputable section

variable {K A B P D J : Type*} [Field K]

def radial (x : A → K) (y : B → K) : B → A → K := fun j i => y j * x i

def lift (x u : A → K) (y v : B → K) : B → A → K :=
  fun j i => y j * u i + v j * x i

def probe (φ : (A → K) →ₗ[K] K) (ψ : (B → K) →ₗ[K] K) : (B → A → K) →ₗ[K] K where
  toFun M := ψ (fun j => φ (M j))
  map_add' M N := by
    change ψ (fun j => φ (M j + N j)) = _
    simp_rw [map_add]
    exact map_add ψ (fun j => φ (M j)) (fun j => φ (N j))
  map_smul' a M := by
    change ψ (fun j => φ (a • M j)) = _
    simp_rw [map_smul]
    exact map_smul ψ a (fun j => φ (M j))

theorem probe_radial (φ : (A → K) →ₗ[K] K) (ψ : (B → K) →ₗ[K] K)
    (x : A → K) (y : B → K) : probe φ ψ (radial x y) = φ x * ψ y := by
  change ψ (fun j => φ (y j • x)) = _
  have h : (fun j => φ (y j • x)) = φ x • y := by
    funext j
    simp [mul_comm]
  rw [h,map_smul,smul_eq_mul]

theorem probe_lift (φ : (A → K) →ₗ[K] K) (ψ : (B → K) →ₗ[K] K)
    (x u : A → K) (y v : B → K) :
    probe φ ψ (lift x u y v) = φ u * ψ y + φ x * ψ v := by
  change probe φ ψ (radial u y + radial x v) = _
  rw [map_add,probe_radial,probe_radial]

/-- The span seen on the second axis when singleton `i` is tested.
    No independence of these generators, and no velocity of i, is assumed. -/
def blockers (Y : P → B → K) (y v : J → B → K) (i : J) : Submodule K (B → K) :=
  span K (Set.range Y ∪ y '' {j | j ≠ i} ∪ v '' {j | j ≠ i})

variable [Fintype P] [Fintype D] [Fintype J]

/-- An actual zero relation forces both the singleton coefficients and
    their radial coefficients to vanish, even allowing any old relation. -/
theorem peel (X : P → A → K) (Y : P → B → K)
    (U : D → A → K) (V : D → B → K) (p : D → P)
    (x u : J → A → K) (y v : J → B → K)
    (hx : ∀ i, x i ∉ span K (Set.range X))
    (hu : ∀ i, u i ∉ span K (insert (x i) (Set.range X)))
    (hy : ∀ i, y i ∉ blockers Y y v i)
    (f : D → K) (g : J → K) (s : P → K) (t : J → K)
    (h : (∑ d, f d • lift (X (p d)) (U d) (Y (p d)) (V d)) +
        (∑ j, g j • lift (x j) (u j) (y j) (v j)) =
        (∑ l, s l • radial (X l) (Y l)) + (∑ j, t j • radial (x j) (y j))) :
    ∀ i, g i = 0 ∧ t i = 0 := by
  classical
  intro i
  obtain ⟨ψ, hψ, hblock⟩ := exists_le_ker_of_notMem (hy i)
  have ψY (j : P) : ψ (Y j) = 0 :=
    hblock (subset_span (Or.inl (Or.inl (Set.mem_range_self j))))
  have ψy (j) (hj : j ≠ i) : ψ (y j) = 0 :=
    hblock (subset_span (Or.inl (Or.inr ⟨j,hj,rfl⟩)))
  have ψv (j) (hj : j ≠ i) : ψ (v j) = 0 :=
    hblock (subset_span (Or.inr ⟨j,hj,rfl⟩))
  have test (φ : (A → K) →ₗ[K] K) (hX : ∀ l, φ (X l) = 0) :
      g i * (φ (u i) * ψ (y i) + φ (x i) * ψ (v i)) = t i * (φ (x i) * ψ (y i)) := by
    have he := congrArg (probe φ ψ) h
    simp only [map_add,map_sum,map_smul,probe_radial,probe_lift,ψY,hX,mul_zero,zero_mul,
      zero_add,smul_eq_mul,Finset.sum_const_zero] at he
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i] at he
    · exact he
    · intro j _ hj
      rw [ψy j hj,mul_zero,mul_zero]
    · simp
    · intro j _ hj
      rw [ψy j hj,ψv j hj,mul_zero,mul_zero,zero_add,mul_zero]
    · simp
  obtain ⟨φ, hφ, hφk⟩ := exists_le_ker_of_notMem (hu i)
  have hφx : φ (x i) = 0 := hφk (subset_span (Set.mem_insert _ _))
  have he := test φ (fun l => hφk (subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self l))))
  rw [hφx,zero_mul,zero_mul,add_zero,mul_zero] at he
  have hg := (mul_eq_zero.mp he).resolve_right (mul_ne_zero hφ hψ)
  obtain ⟨φ', hφ', hφ'k⟩ := exists_le_ker_of_notMem (hx i)
  have ht := test φ' (fun l => hφ'k (subset_span (Set.mem_range_self l)))
  rw [hg,zero_mul] at ht
  exact ⟨hg,(mul_eq_zero.mp ht.symm).resolve_right (mul_ne_zero hφ' hψ)⟩

/-- Full and singleton tangents are independent modulo the *combined*
    selected radials.  There is no ambient assertion of independence
    modulo all labels (which is false in the application). -/
theorem mixed_independent (X : P → A → K) (Y : P → B → K)
    (U : D → A → K) (V : D → B → K) (p : D → P)
    (x u : J → A → K) (y v : J → B → K)
    (hx : ∀ i, x i ∉ span K (Set.range X))
    (hu : ∀ i, u i ∉ span K (insert (x i) (Set.range X)))
    (hy : ∀ i, y i ∉ blockers Y y v i)
    (hfull : LinearIndependent K (fun d =>
      (span K (Set.range (fun l => radial (X l) (Y l)))).mkQ
        (lift (X (p d)) (U d) (Y (p d)) (V d)))) :
    LinearIndependent K (fun l : D ⊕ J =>
      (span K (Set.range (fun h => radial (X h) (Y h)) ∪
        Set.range (fun i => radial (x i) (y i)))).mkQ
          (Sum.elim (fun d => lift (X (p d)) (U d) (Y (p d)) (V d))
            (fun i => lift (x i) (u i) (y i) (v i)) l)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl,Sum.elim_inr,← map_smul,← map_sum,← map_add] at hc
  have hm := (Quotient.mk_eq_zero _).mp hc
  rw [span_union] at hm
  obtain ⟨w,hw,z,hz,he⟩ := mem_sup.mp hm
  obtain ⟨s,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hw
  obtain ⟨t,rfl⟩ := (mem_span_range_iff_exists_fun K).mp hz
  have h := peel X Y U V p x u y v hx hu hy (c ∘ Sum.inl) (c ∘ Sum.inr) s t he.symm
  have hg (i) : c (.inr i) = 0 := (h i).1
  have ht (i) : t i = 0 := (h i).2
  simp only [hg,ht,zero_smul,Finset.sum_const_zero,add_zero] at he
  rintro (d|i)
  · apply Fintype.linearIndependent_iff.mp hfull (c ∘ Sum.inl) _ d
    simp only [Function.comp_apply,← map_smul,← map_sum]
    exact (Quotient.mk_eq_zero _).mpr ((mem_span_range_iff_exists_fun K).mpr ⟨s,he⟩)
  · exact hg i

#print axioms peel
#print axioms mixed_independent

end
end RectangularH3.FortyEight.Mixed
