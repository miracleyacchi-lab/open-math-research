import FortyEightSection25
import FortyEightJetBridge25
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Recover the outside differential from polynomial incidence, not
    from an arbitrary motion map. Differentiating is purely formal,
    so no analytic chart-selection assertion is used. -/
namespace RectangularH3.FortyEight
open MvPolynomial Module
noncomputable section
variable {a b r p N : ℕ} {σ I : Type*}

def sectionValue28 (z : σ → ℂ) (Y : Fin b → Fin a → MvPolynomial σ ℂ) :
    Fin b → Fin a → ℂ := fun j k => eval z (Y j k)

def sectionEq28 (F : I → Fin b → Fin a → MvPolynomial σ ℂ)
    (Y : Fin b → Fin a → MvPolynomial σ ℂ) : Prop :=
  ∀ i, ∑ j, ∑ k, F i j k * Y j k = 0

def sectionMap28 (z : σ → ℂ) (F : I → Fin b → Fin a → MvPolynomial σ ℂ) :
    (Fin b → Fin a → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := ∑ j, ∑ k, eval z (F i j k) * v j k
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by funext i; simp [Finset.mul_sum,mul_left_comm]

def sectionDeriv28 (z : σ → ℂ) (v : σ) (F : I → Fin b → Fin a → MvPolynomial σ ℂ) :
    (Fin b → Fin a → ℂ) →ₗ[ℂ] (I → ℂ) :=
  -sectionMap28 z (fun i j k => pderiv v (F i j k))

def sectionJet28 (z : σ → ℂ) (v : σ) (Y : Fin b → Fin a → MvPolynomial σ ℂ) :
    Fin b → Fin a → ℂ := fun j k => eval z (pderiv v (Y j k))

theorem section_mem28 (z : σ → ℂ) (F : I → Fin b → Fin a → MvPolynomial σ ℂ)
    (Y : Fin b → Fin a → MvPolynomial σ ℂ) (h : sectionEq28 F Y) :
    sectionValue28 z Y ∈ LinearMap.ker (sectionMap28 z F) := by
  apply LinearMap.mem_ker.mpr
  funext i
  have e := congrArg (eval z) (h i)
  rw [map_zero] at e
  simp only [map_sum,map_mul] at e
  exact e

theorem section_equations28 (z : σ → ℂ) (v : σ)
    (F : I → Fin b → Fin a → MvPolynomial σ ℂ)
    (Y : Fin b → Fin a → MvPolynomial σ ℂ) (h : sectionEq28 F Y) :
    sectionDeriv28 z v F (sectionValue28 z Y) = sectionMap28 z F (sectionJet28 z v Y) := by
  funext i
  have e := congrArg (eval z) (congrArg (pderiv v) (h i))
  simp only [map_sum,pderiv_mul,map_add,map_mul,map_zero,Finset.sum_add_distrib] at e
  exact neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact e)

def radialSection28 (a b : ℕ) (t : Fin r) :
    Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ :=
  fun j k => X (t,Sum.inr j) * X (t,Sum.inl k)

theorem radial_value28 (z : Marks25 r a b → ℂ) (t : Fin r) :
    sectionValue28 z (radialSection28 a b t) = Radial25 z t := by
  funext j k
  simp [sectionValue28,radialSection28,Radial25]

theorem radial_jet28 (z : Marks25 r a b → ℂ) (i t : Fin r) (j : Fin b) :
    sectionJet28 z (i,Sum.inr j) (radialSection28 a b t) =
      if t = i then Pi.single j (fun k => z (i,Sum.inl k)) else 0 := by
  funext l k
  by_cases h : t = i
  · subst t
    by_cases he : l = j
    · subst l
      simp [sectionJet28,radialSection28]
    · simp [sectionJet28,radialSection28,he]
  · simp [sectionJet28,radialSection28,h]

#print axioms section_mem28
#print axioms section_equations28
#print axioms radial_jet28
end
end RectangularH3.FortyEight
