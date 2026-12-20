import Upper47RawProductMatrices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.External.Upper47

open MvPolynomial RectangularH3.Packet Matrix
noncomputable section

variable {G : Type*} (L : MarkedLayout G) (g h : G)

def zeroPrivateCell (k : Nat) (ha : k + L.unmarked g = L.a)
    (hw : 0 < L.width g) (i : Fin (L.unmarked g)) :
    {q : Cell L g // k ≤ q.1.val ∧ 0 ≤ q.2.val} :=
  ⟨(⟨k+i.val, by have := i.isLt; omega⟩,⟨0,hw⟩),by simp⟩

/-- One row per original private unknown: assign the unmarked first axes
to successive high rows, and use the sole ordinary second coordinate. -/
def zeroPrivateMinor (k : Nat) (ha : k + L.unmarked g = L.a)
    (hw : 0 < L.width g) : RawMinor (PairVar L g h) :=
  ⟨L.unmarked g, fun i j => rawPrivate L g h k 0 (zeroPrivateCell L g k ha hw i) j⟩

def zeroPrivateIntWitness (k : Nat) : PairVar L g h → ℤ :=
  fun z =>
    if e : z.val.1 = g then
      let v : GroupVar L g := cast (congrArg (GroupVar L) e) z.val.2
      v.2.elim (fun a => if a.val = k+v.1.val then 1 else 0) (fun _ => 1)
    else 0

theorem zeroPrivate_atInt_is_one (k : Nat) (ha : k + L.unmarked g = L.a)
    (hw : 0 < L.width g) :
    (zeroPrivateMinor L g h k ha hw).atInt (zeroPrivateIntWitness L g h k) = 1 := by
  ext i j
  change MvPolynomial.eval (zeroPrivateIntWitness L g h k)
    (rawPrivate L g h k 0 (zeroPrivateCell L g k ha hw i) j) = _
  simp only [rawPrivate,rawProduct,map_mul,MvPolynomial.eval_X,
    zeroPrivateIntWitness,srcVar,dif_pos rfl,cast_eq,Sum.elim_inl,Sum.elim_inr,mul_one,
    zeroPrivateCell,Matrix.one_apply]
  have he : k+i.val = k+j.val ↔ i=j := by simp
  rw [he]

/-- Kernel zero is a genuine raw coefficient condition, not only a
zero size reported by the finite witness. -/
def zeroPrivateEquation (k : Nat) (x : PairVar L g h → ℂ) : Prop :=
  ∀ v : Fin (L.unmarked g) → ℂ,
    ((rawPrivate L g h k 0).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v = 0 → v=0

theorem zeroPrivateEquation_open (k : Nat) (ha : k + L.unmarked g = L.a)
    (hw : 0 < L.width g) :
    Chart (zeroPrivateEquation L g h k) := by
  let M := zeroPrivateMinor L g h k ha hw
  let x₀ := zeroPrivateIntWitness L g h k
  have hmod : ((M.atInt x₀).map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by
    rw [show M.atInt x₀ = 1 from zeroPrivate_atInt_is_one L g h k ha hw]
    change (Int.castRingHom (ZMod 1009)).mapMatrix (1 : Matrix (Fin (L.unmarked g))
      (Fin (L.unmarked g)) ℤ) |>.det ≠ 0
    rw [map_one,Matrix.det_one]
    exact one_ne_zero
  obtain ⟨P,hP,hgood⟩ := M.chart_of_mod_witness x₀ hmod
  refine ⟨P,hP,fun x hx v hv => ?_⟩
  have hi : Function.Injective (M.atComplex x).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (hgood x hx).isUnit)
  apply hi
  rw [Matrix.mulVec_zero]
  funext i
  exact congrFun hv (zeroPrivateCell L g k ha hw i)

end

def literalZeroSelf25 : MarkedLayout Unit where
  a := 25
  width _ := 1
  unmarked _ := 19
  mark _ := none

def literalZeroMarkedTarget25 : MarkedLayout Bool where
  a := 25
  width | false => 1 | true => 4
  unmarked | false => 19 | true => 73
  mark | false => none | true => some (1,0)

/-- Original nullity-zero self key (25,6,1,6,0,1,6,0,1). -/
theorem literalZeroSelf25_private_open :
    Chart (zeroPrivateEquation literalZeroSelf25 () () 6) :=
  zeroPrivateEquation_open _ _ _ 6 rfl (by decide)

/-- Original nullity-zero marked-target key (25,6,1,6,0,4,26,1,0).
Only the source's private kernel is needed to force the reduced equation
unknown to vanish; the target mark is kept in the raw layout. -/
theorem literalZeroMarkedTarget25_private_open :
    Chart (zeroPrivateEquation literalZeroMarkedTarget25 false true 6) :=
  zeroPrivateEquation_open _ _ _ 6 rfl (by decide)

#print axioms literalZeroSelf25_private_open
#print axioms literalZeroMarkedTarget25_private_open
end RectangularH3.External.Upper47
