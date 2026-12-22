import X2NativePivotGuard0245
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators
noncomputable section

variable {K σ G I₀ J₀ I J : Type*} [Field K] [Fintype G] [Fintype I₀] [Fintype J₀]
variable {B Q T W WP WC : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
local notation "R" => MvPolynomial σ K
local notation "F" => Site0203 B Q T

/-- Single principal physical test. The original native top-pivot and
slope conditions are pulled back by the actual chart substitution;
the remaining product contains the very same owner source determinants. -/
def cotypePrincipalPhysicalTest1521
    (origin : NativeCoord0203 G I₀ J₀ B Q T W WP WC → R)
    (S : ∀g, Matrix (F g) (F g) R)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) : R :=
  bind₁ origin (nativeSimpleGuardPoly0245 g p SY SZ) * ∏ u, (S u).det

theorem cotype_principal_physical_iff1521
    (origin : NativeCoord0203 G I₀ J₀ B Q T W WP WC → R)
    (S : ∀g, Matrix (F g) (F g) R)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (t : σ → K) :
    eval t (cotypePrincipalPhysicalTest1521 origin S g p SY SZ) ≠ 0 ↔
      NativePivotGuard0203 (decodeNative0203 (fun l => eval t (origin l))) g p SY SZ ∧
      (∀ u, ((S u).map (eval t)).det ≠ 0) := by
  have hBind : eval t (bind₁ origin (nativeSimpleGuardPoly0245 g p SY SZ)) =
      eval (fun l => eval t (origin l)) (nativeSimpleGuardPoly0245 g p SY SZ) :=
    eval₂Hom_bind₁ (RingHom.id K) t origin _
  have hDet (u : G) : eval t (S u).det = ((S u).map (eval t)).det := by
    simpa only [RingHom.mapMatrix_apply] using (eval t).map_det (S u)
  rw [cotypePrincipalPhysicalTest1521,map_mul,hBind,mul_ne_zero_iff,native_simple_guard_iff0245,map_prod]
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,hDet]

/-- A single original admissible physical seed proves that the principal
test itself is not the zero polynomial. It does not use genericity on the
unconstrained affine space of native coordinates. -/
theorem cotype_principal_physical_nonzero1521
    (origin : NativeCoord0203 G I₀ J₀ B Q T W WP WC → R)
    (S : ∀g, Matrix (F g) (F g) R)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (t : σ → K)
    (ht : NativePivotGuard0203 (decodeNative0203 (fun l => eval t (origin l))) g p SY SZ)
    (hd : ∀u, ((S u).map (eval t)).det ≠ 0) :
    Generic (fun t => NativePivotGuard0203
      (decodeNative0203 (fun l => eval t (origin l))) g p SY SZ ∧
      ∀u, ((S u).map (eval t)).det ≠ 0) := by
  let f := cotypePrincipalPhysicalTest1521 origin S g p SY SZ
  have hf := (cotype_principal_physical_iff1521 origin S g p SY SZ t).mpr ⟨ht,hd⟩
  exact ⟨f,fun hn => hf (by rw [show cotypePrincipalPhysicalTest1521 origin S g p SY SZ = 0 from hn,map_zero]),
    fun t ht => (cotype_principal_physical_iff1521 origin S g p SY SZ t).mp ht⟩

#print axioms cotype_principal_physical_iff1521
#print axioms cotype_principal_physical_nonzero1521
end
end RectangularH3.X2
