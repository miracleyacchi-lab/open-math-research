import HardRowsG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {a b c : ℕ}

def crossFormU (H : Vec b →ₗ[ℂ] ℂ) (i j k : Fin a) : MvPolynomial (TiltPar a b c) ℂ :=
  ∑ l : Fin b, C (H (Pi.single l 1)) * ddPoly i j k (.inl l)
def crossFormV (H : Vec c →ₗ[ℂ] ℂ) (i j k : Fin a) : MvPolynomial (TiltPar a b c) ℂ :=
  ∑ l : Fin c, C (H (Pi.single l 1)) * ddPoly i j k (.inr l)

theorem formU_eval (H : Vec b →ₗ[ℂ] ℂ) (i j k : Fin a) (p : TiltPar a b c → ℂ) :
    eval p (crossFormU H i j k) = H (dd (tiltU p) i j k) := by
  simp only [crossFormU,map_sum,map_mul,eval_C,ddPoly_U]
  let E : Vec b →ₗ[ℂ] Vec 1 :=
    ⟨⟨fun x _ => H x,by intro x y; funext j; exact H.map_add x y⟩,
      by intro z x; funext j; exact H.map_smul z x⟩
  exact qmap_coord E _ 0
theorem formV_eval (H : Vec c →ₗ[ℂ] ℂ) (i j k : Fin a) (p : TiltPar a b c → ℂ) :
    eval p (crossFormV H i j k) = H (dd (tiltV p) i j k) := by
  simp only [crossFormV,map_sum,map_mul,eval_C,ddPoly_V]
  let E : Vec c →ₗ[ℂ] Vec 1 :=
    ⟨⟨fun x _ => H x,by intro x y; funext j; exact H.map_add x y⟩,
      by intro z x; funext j; exact H.map_smul z x⟩
  exact qmap_coord E _ 0

/-- The genuine reserved-edge transfer coefficient of G59 Eq. (2), as a
matrix of polynomials from the donor normalized difference columns to
the recipient old-span quotient. The two slope ratios are encoded in
alpha and beta; Hy, Hz are the actual reserved coordinate functionals. -/
def crossed {E : Type*} (i k : Fin a) (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ)
    (α β : ℂ) (Y Z : E → ℂ) : Matrix E (Diff i k) (MvPolynomial (TiltPar a b c) ℂ) :=
  fun l j => C (α * Y l) * crossFormU Hy i j.val k +
    C (β * Z l) * crossFormV Hz i j.val k
theorem crossed_eval {E : Type*} (i k : Fin a) (Hy : Vec b →ₗ[ℂ] ℂ) (Hz : Vec c →ₗ[ℂ] ℂ)
    (α β : ℂ) (Y Z : E → ℂ) (p : TiltPar a b c → ℂ) (l : E) (j : Diff i k) :
    eval p (crossed i k Hy Hz α β Y Z l j) =
      α * Hy (dd (tiltU p) i j.val k) * Y l + β * Hz (dd (tiltV p) i j.val k) * Z l := by
  simp only [crossed,map_add,map_mul,eval_C,formU_eval,formV_eval]
  ring
#print axioms crossed_eval
end
end RectangularH3.G59
