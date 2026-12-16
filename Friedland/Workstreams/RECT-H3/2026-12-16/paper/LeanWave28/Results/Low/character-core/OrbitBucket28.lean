import ProjectedTangent
import ContactOpen

/-! Per-weight modular tangent surjectivity can be witnessed at unrelated
parameters. Integer lifting and the product of finitely many nonzero
determinants then give a single complex parameter array for all weights.
No Fourier root in the modular field, and no simultaneous finite-field
specialization, is required.
-/
namespace RectangularH3.OrbitFixed28

variable {a b c n s : ℕ}
variable (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)

abbrev Bucket (h : Fin n) :=
  {q : TensorIndex a b c // A q.1 + (B q.2.1 + C q.2.2) = h}

def block {R : Type*} [Semiring R] (h : Fin n)
    (x : Fin s → Fin a → R) (y : Fin s → Fin b → R) (z : Fin s → Fin c → R) :
    Matrix (Bucket A B C h) (ArmIndex a b c s) R :=
  (tangentMatrix x y z).submatrix (fun q => q.val) id

theorem map_block {R S : Type*} [Semiring R] [Semiring S] (h : Fin n) (m : R →+* S)
    (x : Fin s → Fin a → R) (y : Fin s → Fin b → R) (z : Fin s → Fin c → R) :
    (block A B C h x y z).map m =
      block A B C h (fun t i => m (x t i)) (fun t j => m (y t j)) (fun t k => m (z t k)) := by
  ext q v
  exact congrFun (congrFun (tangentMatrix_map m x y z) q.val) v

def HasBlock (s : ℕ) (h : Fin n) (R : Type*) [Semiring R] : Prop :=
  ∃ x : Fin s → Fin a → R, ∃ y : Fin s → Fin b → R, ∃ z : Fin s → Fin c → R,
    Function.Surjective (block A B C h x y z).mulVec

theorem lift_block {p : ℕ} [Nontrivial (ZMod p)] {h : Fin n}
    (hs : HasBlock A B C s h (ZMod p)) : HasBlock A B C s h ℂ := by
  classical
  obtain ⟨x,y,z,hr⟩ := hs
  let x₀ : Fin s → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin s → Fin b → ℤ := fun t j => ZMod.cast (y t j)
  let z₀ : Fin s → Fin c → ℤ := fun t k => ZMod.cast (z t k)
  have hm : (block A B C h x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      block A B C h x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x :=
      funext fun t => funext fun i => ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t j => Int.castRingHom (ZMod p) (y₀ t j)) = y :=
      funext fun t => funext fun j => ZMod.intCast_zmod_cast (y t j)
    have hz : (fun t k => Int.castRingHom (ZMod p) (z₀ t k)) = z :=
      funext fun t => funext fun k => ZMod.intCast_zmod_cast (z t k)
    rw [map_block, hx, hy, hz]
  have hc : Function.Surjective
      ((block A B C h x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ hr)
  rw [map_block] at hc
  exact ⟨_,_,_,hc⟩

open MvPolynomial

noncomputable def polynomialBlock (s : ℕ) (h : Fin n) :
    Matrix (Bucket A B C h) (ArmIndex a b c s) (MvPolynomial (ArmIndex a b c s) ℂ) :=
  block A B C h (fun t i => X (t,.inl i)) (fun t j => X (t,.inr (.inl j)))
    (fun t k => X (t,.inr (.inr k)))

theorem eval_block (h : Fin n) (p : ArmIndex a b c s → ℂ) :
    (polynomialBlock A B C s h).map (eval p) =
      block A B C h (fun t i => p (t,.inl i)) (fun t j => p (t,.inr (.inl j)))
        (fun t k => p (t,.inr (.inr k))) := by
  unfold polynomialBlock
  rw [map_block]
  simp only [eval_X]

theorem simultaneous_blocks
    (hs : ∀ h : Fin n, HasBlock A B C s h ℂ) :
    ∃ x : Fin s → Fin a → ℂ, ∃ y : Fin s → Fin b → ℂ, ∃ z : Fin s → Fin c → ℂ,
      ∀ h : Fin n, Function.Surjective (block A B C h x y z).mulVec := by
  classical
  have hh (h : Fin n) : ∃ p : ArmIndex a b c s → ℂ, Function.Surjective
      ((polynomialBlock A B C s h).map (eval p)).mulVec := by
    obtain ⟨x,y,z,hxyz⟩ := hs h
    let p : ArmIndex a b c s → ℂ := fun (t,d) => match d with
      | .inl i => x t i
      | .inr (.inl j) => y t j
      | .inr (.inr k) => z t k
    refine ⟨p, ?_⟩
    rw [eval_block]
    exact hxyz
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective
    (I:=Bucket A B C) (J:=fun _ => ArmIndex a b c s) (polynomialBlock A B C s) hh
  refine ⟨fun t i => p (t,.inl i), fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)), ?_⟩
  intro h
  rw [← eval_block]
  exact hp h

#print axioms lift_block
#print axioms simultaneous_blocks
end RectangularH3.OrbitFixed28
