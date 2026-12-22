import X2NearTaggedAffine1300
import X2NearPivot0922
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.X2
open G29OneTarget MvPolynomial
open scoped BigOperators TensorProduct

variable {a b c r : ℕ} {G : Type*} {I J H : G → Type*}
variable {m n d : G → ℕ} [∀ g, Fintype (J g)] [∀ g, DecidableEq (J g)]

private theorem nearRestoreOne1328 {k : Type*} [Field k] [Infinite k]
    (p : MvPolynomial (Fin 3) k) (x : Fin 3 → k) (i : Fin 3)
    (hx : eval x p ≠ 0) :
    ∃ t : k, t ≠ 0 ∧ eval (Function.update x i t) p ≠ 0 := by
  classical
  let g : Fin 3 → Polynomial k := fun j =>
    if j = i then Polynomial.X else Polynomial.C (x j)
  let q := p.eval₂ Polynomial.C g
  have hq (t : k) : q.eval t = eval (Function.update x i t) p := by
    change Polynomial.evalRingHom t (p.eval₂ Polynomial.C g) = _
    rw [MvPolynomial.hom_eval₂]
    have hh : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
      ext z
      simp
    rw [hh, MvPolynomial.eval₂_id]
    have he : (fun j => Polynomial.evalRingHom t (g j)) = Function.update x i t := by
      funext j
      by_cases hji : j = i <;> simp [g, Function.update, hji]
    rw [he]
  have hupdate : Function.update x i (x i) = x := by
    funext j
    by_cases hji : j=i <;> simp [Function.update,hji]
  have hn : q ≠ 0 := by
    intro h
    apply hx
    rw [← hupdate, ← hq, h, Polynomial.eval_zero]
  have hn' : Polynomial.X * q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hn
  by_contra h
  apply hn'
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
  by_cases ht : t = 0
  · rw [ht,zero_mul]
  · have htq : eval (Function.update x i t) p = 0 := by
      by_contra hz
      exact h ⟨t,ht,hz⟩
    rw [hq,htq,mul_zero]

/-- Given the simultaneous local hypotheses, restore one nonzero carry
for the actual full matrix, including its true off-target coefficients. -/
theorem near_tagged_common_rho1237
    [Fintype G] [∀ g, Fintype (I g)] [∀ g, Fintype (H g)]
    (recv : G → Fin a)
    (P : (g : G) → (Fin b → ℂ) →ₗ[ℂ] (I g → ℂ))
    (Q : (g : G) → (Fin c → ℂ) →ₗ[ℂ] (J g → ℂ))
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (p : (g : G) → H g → Fin r) (basic : (g : G) → Fin (m g) → H g)
    (pn : (g : G) → Fin (n g) → Fin r) (s : (g : G) → H g → ℂ)
    (tilt : (g : G) → Fin (n g) → Fin a → ℂ)
    (w : (g : G) → Fin (d g) → Fin (m g) → ℂ)
    (v : (g : G) → Fin (d g) → Fin (n g) → ℂ) :
    let L := nearTaggedMatrix1237 recv P Q y z p basic pn s tilt w v
    Function.Injective (L 0).transpose.mulVec →
    ∃ ρ : ℂ, ρ ≠ 0 ∧ Function.Injective (L ρ).transpose.mulVec := by
  classical
  intro L hL
  let M : Matrix (Σ g, I g × J g) (Σ g, H g ⊕ (Fin (d g) × H g))
      (MvPolynomial (Fin 3) ℂ) :=
    fun i j => C (L 0 i j) + X 2 * C (L 1 i j - L 0 i j)
  let _ : Infinite ℂ := Infinite.of_injective (fun j : ℕ => (j : ℂ)) Nat.cast_injective
  have hRead (x : Fin 3 → ℂ) : M.map (eval x) = L (x 2) :=
    near_tagged_affine_read1237 recv P Q y z p basic pn s tilt w v x
  obtain ⟨pick,hpick⟩ := near_minor_pivot_of_kernel0922 M (by
    rw [hRead]
    exact hL)
  obtain ⟨ρ,hρ,hp⟩ := nearRestoreOne1328 (M.submatrix id pick).det 0 2 hpick
  let t : Fin 3 → ℂ := Function.update 0 2 ρ
  have ht : t 2 = ρ := by simp [t]
  have he : (eval t).mapMatrix (M.submatrix id pick) = (L ρ).submatrix id pick := by
    ext i j
    have hi := congrArg (fun A : Matrix (Σ g, I g × J g) (Σ g, H g ⊕ (Fin (d g) × H g)) ℂ =>
      A i (pick j)) (hRead t)
    rw [ht] at hi
    exact hi
  have hd : ((L ρ).submatrix id pick).transpose.det ≠ 0 := by
    change eval t (M.submatrix id pick).det ≠ 0 at hp
    rw [(eval t).map_det (M.submatrix id pick),he] at hp
    rwa [Matrix.det_transpose]
  refine ⟨ρ,hρ,?_⟩
  intro u v huv
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  funext i
  exact congrFun huv (pick i)

#print axioms near_tagged_common_rho1237
end RectangularH3.X2
