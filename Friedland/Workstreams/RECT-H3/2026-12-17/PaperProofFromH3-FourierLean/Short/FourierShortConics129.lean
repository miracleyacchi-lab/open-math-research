import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Literal four-coordinate conics and two-coordinate quotient of the short
STATIONARY_FOURIER construction. This chunk has no moving quotient hypotheses. -/
namespace RectangularH3.FortyEight.FourierShort
open Matrix
noncomputable section

variable {K : Type*} [Field K]

abbrev V4 (K : Type*) := Fin 4 → K
abbrev V2 (K : Type*) := Fin 2 → K

def b (z : K) : V4 K := ![1,z,z^2,0]
def a (z : K) : V4 K := ![z,0,1-z,z^2-z]
def binf : V4 K := ![0,0,1,0]
def w : V4 K := ![0,0,0,1]

/-- The common plane is given by these two literal identifications, not
two separately sampled copies of the marked columns. -/
theorem shared_lines : b (0 : K) = a 1 ∧ (binf : V4 K) = a 0 := by
  constructor <;> funext i <;> fin_cases i <;> simp [a,b,binf]

def two (u lam : K) : Matrix (Fin 2) (Fin 4) K :=
  !![-lam, 1 + u * lam, -u, 0;
     -lam, 1, 0, u-lam]

def twoLin (u lam : K) : V4 K →ₗ[K] V2 K := (two u lam).mulVecLin

theorem two_B (u lam z : K) :
    twoLin u lam (b z) = ![(z-lam)*(1-u*z), z-lam] := by
  funext i
  fin_cases i <;>
    simp [twoLin,two,b,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem two_A (u lam z : K) (h : u-lam ≠ 0) :
    twoLin u lam (a z) =
      ![(u-lam)*(z-u/(u-lam)), (u-lam)*(z-u/(u-lam))*z] := by
  funext i
  fin_cases i <;>
    simp [twoLin,two,a,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
    field_simp [h] <;> ring

theorem two_w (u lam : K) : twoLin u lam w = ![0,u-lam] := by
  funext i
  fin_cases i <;>
    simp [twoLin,two,w,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem two_B_owner (u lam : K) : twoLin u lam (b lam) = 0 := by
  rw [two_B]
  funext i
  fin_cases i <;> simp

theorem two_A_owner (u lam : K) (h : u-lam ≠ 0) :
    twoLin u lam (a (u/(u-lam))) = 0 := by
  rw [two_A u lam _ h]
  funext i
  fin_cases i <;> simp

/-- The two true shared generators have independent images for nonzero
parameters: the explicit preimage uses just these two coordinates. -/
theorem two_onto (u lam : K) (hu : u ≠ 0) (hl : lam ≠ 0) :
    Function.Surjective (twoLin u lam) := by
  intro y
  refine ⟨![-y 1/lam,0,(y 1-y 0)/u,0], ?_⟩
  funext i
  fin_cases i <;>
    simp [twoLin,two,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
    (field_simp [hu,hl]; try ring)

variable {H : Type*} [DecidableEq H]

def ordMark (h : H) (alpha lam : K) : V4 K × (H → K) :=
  (alpha • b lam, Pi.single h 1)

def noOwnQ (u lam : K) : (V4 K × (H → K)) →ₗ[K] (V2 K × (H → K)) :=
  ((twoLin u lam).comp (LinearMap.fst K _ _)).prod (LinearMap.snd K _ _)

/-- The functional killing w and taking value 1 on B(lam) is the first
literal coordinate. Only the owner output is changed. -/
def ownQ (u lam alpha₀ : K) (h₀ : H) :
    (V4 K × (H → K)) →ₗ[K] (V2 K × (H → K)) where
  toFun z := (twoLin u lam z.1,
    fun h => if h = h₀ then z.1 0 - alpha₀ * z.2 h else z.2 h)
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) ?_
    funext h
    by_cases hh : h = h₀
    · simp only [hh, if_true, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · simp [hh]
  map_smul' k x := by
    refine Prod.ext (map_smul _ _ _) ?_
    funext h
    by_cases hh : h = h₀
    · simp only [hh, if_true, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
    · simp [hh]

theorem noOwnQ_ordinary (u lam dummy alpha : K) (h : H) :
    noOwnQ u lam (ordMark h alpha dummy) =
      (alpha • twoLin u lam (b dummy), Pi.single h 1) := by
  simp [noOwnQ, ordMark]

theorem ownQ_ordinary_main_zero (u lam alpha₀ alpha : K) (h₀ h : H) :
    (ownQ u lam alpha₀ h₀ (ordMark h alpha lam)).1 = 0 := by
  change twoLin u lam (alpha • b lam) = _
  rw [map_smul, two_B_owner, smul_zero]

theorem ownQ_ordinary_own (u lam alpha₀ alpha : K) (h₀ : H) :
    ownQ u lam alpha₀ h₀ (ordMark h₀ alpha lam) =
      (0,Pi.single h₀ (alpha-alpha₀)) := by
  refine Prod.ext (ownQ_ordinary_main_zero u lam alpha₀ alpha h₀ h₀) ?_
  funext h
  by_cases hh : h = h₀ <;> simp [ownQ,ordMark,hh,b,Pi.single_apply]

theorem ownQ_ordinary_other (u lam alpha₀ alpha : K) (h₀ h : H) (hh : h ≠ h₀) :
    ownQ u lam alpha₀ h₀ (ordMark h alpha lam) =
      (0, Pi.single h 1 + Pi.single h₀ alpha) := by
  refine Prod.ext (ownQ_ordinary_main_zero u lam alpha₀ alpha h₀ h) ?_
  funext j
  by_cases hj : j = h₀
  · subst j
    simp [ownQ,ordMark,b,Pi.single_apply,Ne.symm hh]
  · simp [ownQ,ordMark,hj,b,Pi.single_apply]

theorem ownQ_w (u lam alpha₀ : K) (h₀ : H) :
    ownQ u lam alpha₀ h₀ (w,0) = (![0,u-lam],0) := by
  refine Prod.ext (two_w u lam) ?_
  funext j
  by_cases hj : j = h₀ <;> simp [ownQ,hj,w]

omit [DecidableEq H] in
theorem noOwnQ_onto (u lam : K) (hu : u ≠ 0) (hl : lam ≠ 0) :
    Function.Surjective (noOwnQ u lam (H := H)) := by
  rintro ⟨x,y⟩
  obtain ⟨v,hv⟩ := two_onto u lam hu hl x
  exact ⟨(v,y), Prod.ext hv rfl⟩

/-- Row h₀ is recoverable by choosing the ordinary h₀ coefficient.
In the degenerate alpha₀=0 case use the actual killed B(lam) direction,
not division by alpha₀. This formula works uniformly for every alpha₀. -/
theorem ownQ_onto (u lam alpha₀ : K) (hu : u ≠ 0) (hl : lam ≠ 0) (h₀ : H) :
    Function.Surjective (ownQ u lam alpha₀ h₀) := by
  rintro ⟨x,y⟩
  obtain ⟨v,hv⟩ := two_onto u lam hu hl x
  let k := y h₀ + alpha₀ * y h₀ - v 0
  refine ⟨(v+k • b lam,y), Prod.ext ?_ ?_⟩
  · change twoLin u lam (v+k • b lam) = x
    rw [map_add, map_smul, two_B_owner, smul_zero, add_zero, hv]
  · funext j
    by_cases hj : j = h₀
    · subst j
      simp [ownQ,k,b]
      change v 0 + (y h₀ + alpha₀ * y h₀ - v 0) - alpha₀ * y h₀ = y h₀
      ring
    · simp [ownQ,hj]

#print axioms shared_lines
#print axioms two_A
#print axioms two_onto
#print axioms ownQ_ordinary_own
#print axioms ownQ_ordinary_other
#print axioms ownQ_w
#print axioms ownQ_onto
end
end RectangularH3.FortyEight.FourierShort
