import OrbitBucketGrid28

/-!
Mixed character decomposition with literal coordinate anchors.  The free
arrays may be chosen independently over any finite residue ring for each
character.  Anchor triples are the same across characters.  Only free
array entries are variables in the simultaneous nonvanishing argument.
-/
namespace RectangularH3.OrbitFixed28.Anchor
open CyclicMultiBlock24

variable {a b c n s f : ℕ}
variable (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
variable (α : Fin f → Fin a) (β : Fin f → Fin b) (γ : Fin f → Fin c)

def fixed {R : Type*} [Zero R] [One R]
    (x : Fin s → Fin a → R) (t : Fin (s+f)) (i : Fin a) : R :=
  (finSumFinEquiv.symm t).elim (fun d => x d i) (fun l => if α l = i then 1 else 0)

theorem map_fixed {R S : Type*} [Semiring R] [Semiring S] (m : R →+* S)
    (x : Fin s → Fin a → R) :
    (fun t i => m (fixed α x t i)) = fixed α (fun t i => m (x t i)) := by
  funext t i
  unfold fixed
  cases (finSumFinEquiv.symm t : Fin s ⊕ Fin f) with
  | inl d => rfl
  | inr e => simp [apply_ite m]

def matrix {R : Type*} [Semiring R] (h : Fin n)
    (x : Fin s → Fin a → R) (y : Fin s → Fin b → R) (z : Fin s → Fin c → R) :
    Matrix (Bucket A B C h) (ArmIndex a b c (s+f)) R :=
  block A B C h (fixed α x) (fixed β y) (fixed γ z)

theorem map_matrix {R S : Type*} [Semiring R] [Semiring S] (h : Fin n)
    (m : R →+* S) (x : Fin s → Fin a → R) (y : Fin s → Fin b → R)
    (z : Fin s → Fin c → R) :
    (matrix A B C α β γ h x y z).map m =
      matrix A B C α β γ h (fun t i => m (x t i))
        (fun t j => m (y t j)) (fun t k => m (z t k)) := by
  unfold matrix
  rw [map_block, map_fixed, map_fixed, map_fixed]

def Good (s : ℕ) (h : Fin n) (R : Type*) [Semiring R] : Prop :=
  ∃ x : Fin s → Fin a → R, ∃ y : Fin s → Fin b → R, ∃ z : Fin s → Fin c → R,
    Function.Surjective (matrix A B C α β γ h x y z).mulVec

theorem lift_good {p : ℕ} [Nontrivial (ZMod p)] {h : Fin n}
    (hs : Good A B C α β γ s h (ZMod p)) : Good A B C α β γ s h ℂ := by
  classical
  obtain ⟨x,y,z,hr⟩ := hs
  let x₀ : Fin s → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin s → Fin b → ℤ := fun t j => ZMod.cast (y t j)
  let z₀ : Fin s → Fin c → ℤ := fun t k => ZMod.cast (z t k)
  have hm : (matrix A B C α β γ h x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      matrix A B C α β γ h x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x :=
      funext fun t => funext fun i => ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t j => Int.castRingHom (ZMod p) (y₀ t j)) = y :=
      funext fun t => funext fun j => ZMod.intCast_zmod_cast (y t j)
    have hz : (fun t k => Int.castRingHom (ZMod p) (z₀ t k)) = z :=
      funext fun t => funext fun k => ZMod.intCast_zmod_cast (z t k)
    rw [map_matrix, hx, hy, hz]
  have hc : Function.Surjective
      ((matrix A B C α β γ h x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ hr)
  rw [map_matrix] at hc
  exact ⟨_,_,_,hc⟩

open MvPolynomial

noncomputable def poly (s : ℕ) (h : Fin n) :
    Matrix (Bucket A B C h) (ArmIndex a b c (s+f)) (MvPolynomial (ArmIndex a b c s) ℂ) :=
  matrix A B C α β γ h (fun t i => X (t,.inl i)) (fun t j => X (t,.inr (.inl j)))
    (fun t k => X (t,.inr (.inr k)))

theorem evaluate (h : Fin n) (p : ArmIndex a b c s → ℂ) :
    (poly A B C α β γ s h).map (eval p) =
      matrix A B C α β γ h (fun t i => p (t,.inl i)) (fun t j => p (t,.inr (.inl j)))
        (fun t k => p (t,.inr (.inr k))) := by
  unfold poly
  rw [map_matrix]
  simp only [eval_X]

theorem simultaneous
    (hs : ∀ h, Good A B C α β γ s h ℂ) :
    ∃ x : Fin s → Fin a → ℂ, ∃ y : Fin s → Fin b → ℂ, ∃ z : Fin s → Fin c → ℂ,
      ∀ h, Function.Surjective (matrix A B C α β γ h x y z).mulVec := by
  classical
  have hh (h : Fin n) : ∃ p : ArmIndex a b c s → ℂ, Function.Surjective
      ((poly A B C α β γ s h).map (eval p)).mulVec := by
    obtain ⟨x,y,z,hxyz⟩ := hs h
    let p : ArmIndex a b c s → ℂ := fun (t,d) => match d with
      | .inl i => x t i
      | .inr (.inl j) => y t j
      | .inr (.inr k) => z t k
    refine ⟨p, ?_⟩
    rw [evaluate]
    exact hxyz
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective
    (I:=Bucket A B C) (J:=fun _ => ArmIndex a b c (s+f)) (poly A B C α β γ s) hh
  refine ⟨fun t i => p (t,.inl i), fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)), ?_⟩
  intro h
  rw [← evaluate]
  exact hp h

theorem supported {F : Type*} [Field F] (x : Fin s → Fin a → F) :
    homogeneous A (A ∘ α) (fixed α x ∘ finSumFinEquiv) := by
  intro t i hi
  simp only [Function.comp_apply, fixed, Equiv.symm_apply_apply, Sum.elim_inr] at hi
  by_cases e : α t = i
  · exact congrArg A e.symm
  · exact (hi (if_neg e)).elim

theorem covers {F : Type*} [Field F]
    (x : Fin (s+f) → Fin a → F) (y : Fin (s+f) → Fin b → F)
    (z : Fin (s+f) → Fin c → F)
    (hs : ∀ h, Function.Surjective (block A B C h x y z).mulVec) :
    Covers A B C (x ∘ (finSumFinEquiv : Proto s f ≃ _))
      (y ∘ finSumFinEquiv) (z ∘ finSumFinEquiv) := by
  intro h T
  obtain ⟨q,hq⟩ := hs h (fun r => T r.val.1 r.val.2.1 r.val.2.2)
  let e : Proto s f ≃ Fin (s+f) := finSumFinEquiv
  refine ⟨fun t i => q (e t,.inl i), fun t j => q (e t,.inr (.inl j)),
    fun t k => q (e t,.inr (.inr k)), ?_⟩
  intro i j k he
  have hv : (tangentMatrix x y z).mulVec q (i,j,k) = T i j k :=
    congrFun hq ⟨(i,j,k),he⟩
  rw [tangentMatrix_action, ← e.sum_comp] at hv
  rw [← hv]
  simp only [arm, Function.comp_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [e]
  ring

/-- The anchors may have arbitrary coordinates; no primitivity hypothesis
is placed on any of the finite rings. Only the common complex specialization
uses character interpolation. -/
theorem grid [NeZero n] {p : ℕ} [Nontrivial (ZMod p)]
    (hs : ∀ h, Good A B C α β γ s h (ZMod p)) : GridSpan a b c (s*n+f) := by
  obtain ⟨x,y,z,hxyz⟩ := simultaneous A B C α β γ
    (fun h => lift_good A B C α β γ (hs h))
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hr : IsPrimitiveRoot r n := Complex.isPrimitiveRoot_exp n (NeZero.ne _)
  have hi : Function.Injective (fun d : Fin n => r ^ d.val) := by
    intro d e he
    exact Fin.ext (hr.pow_inj d.isLt e.isLt he)
  apply grid_of_complex
  apply complexSpan_of_tangent_matrix
    (orbit (powTable r) A (fixed α x ∘ finSumFinEquiv) ∘ labelEquiv s n f)
    (orbit (powTable r) B (fixed β y ∘ finSumFinEquiv) ∘ labelEquiv s n f)
    (orbit (powTable r) C (fixed γ z ∘ finSumFinEquiv) ∘ labelEquiv s n f)
  exact orbit_surj (powTable r) (powTable_add hr.pow_eq_one) (tableMap_pow_surj hi)
    A B C (A ∘ α) (B ∘ β) (C ∘ γ)
    (fixed α x ∘ finSumFinEquiv) (fixed β y ∘ finSumFinEquiv) (fixed γ z ∘ finSumFinEquiv)
    (supported A α x) (supported B β y) (supported C γ z)
    (covers A B C _ _ _ hxyz)

#print axioms lift_good
#print axioms simultaneous
#print axioms covers
#print axioms grid
end RectangularH3.OrbitFixed28.Anchor
