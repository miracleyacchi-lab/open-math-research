import PacketRows

/-!
# FIRST_GAP (1)-(2), without an abstract tangent model

We diagonalize nothing numerically. `pivot` is the literal crossed row at
the full destination and `drift` the simultaneous divided-difference row
at all partial destinations. Every coefficient vector whose pivot sum is
in the ordinary/base image, including a relation shared by many evaluations,
supplies its **joint** drift. Projected receiver tests still have to prove
that these rows fill the required quotient.
-/

namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

def family (f : ListOf r a) (s : Fin r → ℂ) (V : ListOf r a) (θ : ℂ) :
    ListOf r a := fun i => s i • f i + θ • V i

def pivot (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (i j : Fin r) : Ambient a b c := box (f i) (y j) (z i)

def drift (y : ListOf r b) (z : ListOf r c) (s : Fin r → ℂ)
    (V : ListOf r a) (i j : Fin r) : Ambient a b c :=
  (s j - s i)⁻¹ • box (V j - V i) (y j) (z i)

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a)

/-- The off-diagonal case is the literal radial cancellation divided by
the slope difference. For j=i use the ordinary first leg, with zero drift. -/
theorem normalized_radial (i j : Fin r) (hx : x j = x i) (hf : f j = f i)
    (hs : j = i ∨ s j ≠ s i) (θ : ℂ) :
    pivot y z f i j + θ • drift y z s V i j ∈ radial x y z (family f s V θ) := by
  rcases hs with rfl | hs
  · simp only [pivot,drift,sub_self,inv_zero,zero_smul,smul_zero,add_zero]
    exact base_le_radial x y z _ (first_mem x y z _ _)
  have hcross := crossed_in_radial x y z (family f s V θ) i j hx
  have heq : family f s V θ j - family f s V θ i =
      (s j - s i) • f i + θ • (V j - V i) := by
    simp only [family,hf,sub_smul,smul_sub]
    abel
  rw [heq,box_add,box_smul,box_smul] at hcross
  have h := (radial x y z (family f s V θ)).smul_mem (s j-s i)⁻¹ hcross
  rw [smul_add,inv_smul_smul₀ (sub_ne_zero.mpr hs),smul_comm _ θ] at h
  exact h

/-- Global labels e, m give evaluation and middle indices of each allowed
pair. Repeated evaluations and multiple donors use the same f, s, V, x, y, z. -/
structure Plan (J : Type*) (x f : ListOf r a) (s : Fin r → ℂ) where
  eval : J → Fin r
  mid : J → Fin r
  owner : ∀ q, x (mid q) = x (eval q)
  dest : ∀ q, f (mid q) = f (eval q)
  slope : ∀ q, mid q = eval q ∨ s (mid q) ≠ s (eval q)

def rowMap {I : Type*} (rows : J → I → ℂ) : (J → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun u := ∑ q, u q • rows q
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t u := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

variable (p : Plan J x f s)

def pivotMap (p : Plan J x f s) : (J → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap fun q => pivot y z f (p.eval q) (p.mid q)

def driftMap (p : Plan J x f s) : (J → ℂ) →ₗ[ℂ] Ambient a b c :=
  rowMap fun q => drift y z s V (p.eval q) (p.mid q)

def transfer : Submodule ℂ (Ambient a b c) :=
  limitRows (fun θ => radial x y z (family f s V θ))

theorem mixed_sum (u : J → ℂ) (θ : ℂ) :
    pivotMap x y z f s p u + θ • driftMap x y z f s V p u ∈
      radial x y z (family f s V θ) := by
  change (∑ q, u q • pivot y z f (p.eval q) (p.mid q)) +
      θ • (∑ q, u q • drift y z s V (p.eval q) (p.mid q)) ∈ _
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine (radial x y z (family f s V θ)).sum_mem fun q _ => ?_
  rw [smul_comm θ (u q), ← smul_add]
  exact (radial x y z (family f s V θ)).smul_mem _
    (normalized_radial x y z f s V _ _ (p.owner q) (p.dest q) (p.slope q) θ)

/-- Every pivot sum remains available without its partial contributions. -/
theorem pivots_le :
    LinearMap.range (pivotMap x y z f s p) ≤ transfer x y z f s V := by
  rintro _ ⟨u,rfl⟩
  exact leading_mem (w := driftMap x y z f s V p u) fun θ _ =>
    mixed_sum x y z f s V p u θ

/-- Exact ordinary-dependency overflow. The hypothesis is **one relation
in the original image**, not separate solvability in each receiver. -/
theorem overflow (u : J → ℂ)
    (hu : pivotMap x y z f s p u ∈ tangentRows x y z) :
    driftMap x y z f s V p u ∈ transfer x y z f s V :=
  cancellation_mem (v := pivotMap x y z f s p u)
    (fun θ _ => mixed_sum x y z f s V p u θ)
    (fun _ _ => base_le_radial x y z _ hu)

/-- Ordinary rows and full-pivot rows. -/
def front (p : Plan J x f s) : Submodule ℂ (Ambient a b c) :=
  tangentRows x y z ⊔ LinearMap.range (pivotMap x y z f s p)

/-- The allowed coefficient vectors are the preimage of the genuine
ordinary image, often strictly larger than the kernel of the pivot map. -/
def charges (p : Plan J x f s) : Submodule ℂ (J → ℂ) :=
  (tangentRows x y z).comap (pivotMap x y z f s p)

/-- The actual pre-projection limit test. -/
def filled (p : Plan J x f s) : Submodule ℂ (Ambient a b c) :=
  front x y z f s p ⊔
    (charges x y z f s p).map (driftMap x y z f s V p)

theorem front_le : front x y z f s p ≤ transfer x y z f s V := by
  refine sup_le ?_ (pivots_le x y z f s V p)
  intro v hv
  exact constant_mem (fun _ _ => base_le_radial x y z _ hv)

theorem filled_le : filled x y z f s V p ≤ transfer x y z f s V := by
  refine sup_le (front_le x y z f s V p) ?_
  rintro _ ⟨u,hu,rfl⟩
  exact overflow x y z f s V p u hu

/-- Lift both perturbations in the correct order, retaining the very same
labels in all spatial components. -/
theorem lift_filled (h : filled x y z f s V p = ⊤) :
    ∃ θ δ : ℂ, θ ≠ 0 ∧ δ ≠ 0 ∧
      tangentRows (x + δ • family f s V θ) y z = ⊤ := by
  have htr : transfer x y z f s V = ⊤ :=
    top_unique (h ▸ filled_le x y z f s V p)
  obtain ⟨θ,hθ,hr⟩ := exists_top htr
  obtain ⟨δ,hδ,ht⟩ := exists_top hr
  exact ⟨θ,δ,hθ,hδ,ht⟩

end

#print axioms normalized_radial
#print axioms overflow
#print axioms lift_filled

end RectangularH3.Packet
