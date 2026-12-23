import EvenDivisorOwnPhysical1716
import EvenDivisorQFrame1716
namespace RectangularH3.EvenDivisor
open scoped BigOperators Matrix
open Matrix RectangularH3.Four.V24
noncomputable section
/-- One global physical conormal yields all original s-plane quotient
forms. In particular the exposed ζ are the actual old marks' coordinates
in the receiver's own frame; they are not selected by the local tests. -/
theorem physical_all_plane_Q1716 {a B c m r s k l : ℕ}
    (κ : (Fin m ⊕ Fin l) ≃ Fin c)
    (J : Fin s → Fin m ↪ Fin r)
    (t : Fin s → Fin m → ℂ) (ht : ∀ g, Function.Injective (t g))
    (e : Fin s → Fin 2 → Fin a → ℂ) (x : Fin r → Fin a → ℂ)
    (y : Fin r → Fin B → ℂ) (z : Fin r → Fin c → ℂ)
    (hX : ∀ g i h, x (J g i) h=e g 0 h+t g i*e g 1 h)
    (hY : ∀ g, Function.Surjective (Matrix.of (fun v i => y (J g i) v)).mulVec)
    (Q : Fin s → Matrix (Fin k) (Fin 2 × Fin B) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hKer : ∀ g, LinearMap.range (pairMatrix1302 (t g) (fun j=>y (J g j))).mulVecLin =
      LinearMap.ker (Q g).mulVecLin)
    (Z : Fin s → Fin c → Fin c → ℂ)
    (hOwn : ∀ g i, Z g (κ (.inl i))=z (J g i))
    (hFrame : ∀ g, Function.Surjective (Matrix.of (fun j f => Z g f j)).mulVec)
    (Φ : (TensorIndex a B c → ℂ) →ₗ[ℂ] ℂ)
    (hAnn : ∀ w, Φ ((tangentMatrix x y z).mulVec w)=0) :
    ∃ (coord : Fin s → Fin r → Fin c → ℂ)
      (F : Fin s → (Fin l → ℂ) →ₗ[ℂ] (Fin k → ℂ)),
      (∀ g i j, ∑ f, coord g i f * Z g f j = z i j) ∧
      ∀ g i h (v : Fin B → ℂ),
        Φ (fun (a,b,f)=> e g h a*v b*z i f) =
          dotProduct (F g (fun j=>coord g i (κ (.inr j)))) (fun r=>∑ b,Q g r (h,b)*v b) := by
  classical
  have hS (g : Fin s) := physical_own_plane1716 (J g) (t g) (ht g) (e g) x y z (hX g) (hY g) Φ hAnn
  have hF (g : Fin s) :=
    physical_pair_Q_frame_contraction1716 κ (Z g) (e g) (t g) (fun j=>y (J g j))
      (Q g) (hQ g) (hKer g) Φ
      (by intro i; dsimp only; rw [hOwn]; exact (hS g).1 i)
      (fun f j => (hS g).2 (Z g f) j)
  choose F hF using hF
  choose co hco using fun g (i : Fin r) => hFrame g (z i)
  have hr (g : Fin s) (i : Fin r) (j : Fin c) :
      (∑ f, co g i f * Z g f j) = z i j := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using congrFun (hco g i) j
  refine ⟨co,F,hr,?_⟩
  intro g i h v
  simpa only [hr] using hF g h v (co g i)
end
end RectangularH3.EvenDivisor
