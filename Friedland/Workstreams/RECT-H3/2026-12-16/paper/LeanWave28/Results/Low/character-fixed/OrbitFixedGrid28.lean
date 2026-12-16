import OrbitFixedArm28
import MultiBlockGrid24

/-!
Free orbit + fixed label tangent theorem.  The projected hypotheses quantify
over the full target space but constrain only the rows of the given weight.
All blocks use the SAME three prototype arrays. The conclusion constructs
the genuine global tangent map and hence the official bounded grid.
-/
namespace RectangularH3.OrbitFixed28
open CyclicMultiBlock24

variable {F : Type*} [Field F]
variable {a b c n s f : ℕ}

def Covers (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (x : Proto s f → Fin a → F) (y : Proto s f → Fin b → F)
    (z : Proto s f → Fin c → F) : Prop :=
  ∀ h : Fin n, ∀ T : Fin a → Fin b → Fin c → F,
    ∃ u : Proto s f → Fin a → F, ∃ v : Proto s f → Fin b → F, ∃ w : Proto s f → Fin c → F,
      ∀ i j k, A i + (B j + C k) = h →
        arm u y z i j k + arm v x z j i k + arm w x y k i j = T i j k

/-- A separate linear solve in each degree suffices, since the three arms
are interpolated simultaneously for every degree. -/
theorem lift_all
    (K : Fin n → Fin n → F)
    (hm : ∀ d e e', K d (e+e') = K d e * K d e')
    (hs : Function.Surjective (tableMap K))
    (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (α β γ : Fin f → Fin n)
    (x : Proto s f → Fin a → F) (y : Proto s f → Fin b → F)
    (z : Proto s f → Fin c → F)
    (hx : homogeneous A α x) (hy : homogeneous B β y) (hz : homogeneous C γ z)
    (h : Covers A B C x y z) (T : Fin a → Fin b → Fin c → F) :
    ∃ u : Label s n f → Fin a → F, ∃ v : Label s n f → Fin b → F,
      ∃ w : Label s n f → Fin c → F, ∀ i j k,
        arm u (orbit K B y) (orbit K C z) i j k +
        arm v (orbit K A x) (orbit K C z) j i k +
        arm w (orbit K A x) (orbit K B y) k i j = T i j k := by
  classical
  choose U V W hUVW using fun d => h d T
  obtain ⟨u,hu⟩ := lift_arm K hm hs A B C β γ y z hy hz U
  obtain ⟨v,hv⟩ := lift_arm K hm hs B A C α γ x z hx hz V
  obtain ⟨w,hw⟩ := lift_arm K hm hs C A B α β x y hx hy W
  refine ⟨u,v,w,?_⟩
  intro i j k
  rw [hu, hv, hw, add_left_comm (B j) (A i) (C k),
    add_comm (C k) (A i + B j), add_assoc (A i) (B j) (C k)]
  exact hUVW _ i j k rfl

def labelEquiv (s n f : ℕ) : Fin (s*n+f) ≃ Label s n f :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))

theorem orbit_surj
    (K : Fin n → Fin n → F)
    (hm : ∀ d e e', K d (e+e') = K d e * K d e')
    (hs : Function.Surjective (tableMap K))
    (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (α β γ : Fin f → Fin n)
    (x : Proto s f → Fin a → F) (y : Proto s f → Fin b → F)
    (z : Proto s f → Fin c → F)
    (hx : homogeneous A α x) (hy : homogeneous B β y) (hz : homogeneous C γ z)
    (h : Covers A B C x y z) :
    Function.Surjective (tangentMatrix (orbit K A x ∘ labelEquiv s n f)
       (orbit K B y ∘ labelEquiv s n f) (orbit K C z ∘ labelEquiv s n f)).mulVec := by
  let e := labelEquiv s n f
  intro T
  obtain ⟨u,v,w,huvw⟩ := lift_all K hm hs A B C α β γ x y z hx hy hz h
    (fun i j k => T (i,j,k))
  let coef : ArmIndex a b c (s*n+f) → F := fun (t,d) =>
    match d with
    | .inl i => u (e t) i
    | .inr (.inl j) => v (e t) j
    | .inr (.inr k) => w (e t) k
  refine ⟨coef, ?_⟩
  funext r
  rcases r with ⟨i,j,k⟩
  rw [tangentMatrix_action]
  let D (l : Label s n f) :=
    u l i * orbit K B y l j * orbit K C z l k +
    v l j * orbit K A x l i * orbit K C z l k +
    w l k * orbit K A x l i * orbit K B y l j
  calc
    _ = ∑ t, D (e t) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [D, coef, e, Function.comp_apply]
      ring
    _ = ∑ l, D l := e.sum_comp D
    _ = T (i,j,k) := by
      simp only [D, Finset.sum_add_distrib]
      exact huvw i j k

/-- No equal-size character parts, divisibility of dimensions or zero-slack
hypothesis.  The fixed prototypes use exactly f labels, not n*f labels. -/
theorem grid_of_cyclic_fixed [NeZero n] {p : ℕ} [Fact p.Prime]
    (r : ZMod p) (hr : r^n = 1)
    (hi : Function.Injective (fun d : Fin n => r^d.val))
    (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (α β γ : Fin f → Fin n)
    (x : Proto s f → Fin a → ZMod p) (y : Proto s f → Fin b → ZMod p)
    (z : Proto s f → Fin c → ZMod p)
    (hx : homogeneous A α x) (hy : homogeneous B β y) (hz : homogeneous C γ z)
    (h : Covers A B C x y z) : GridSpan a b c (s*n+f) :=
  grid_of_complex (complexSpan_of_mod_tangent _ _ _
    (orbit_surj (powTable r) (powTable_add hr) (tableMap_pow_surj hi)
      A B C α β γ x y z hx hy hz h))

#print axioms lift_all
#print axioms orbit_surj
#print axioms grid_of_cyclic_fixed
end RectangularH3.OrbitFixed28
