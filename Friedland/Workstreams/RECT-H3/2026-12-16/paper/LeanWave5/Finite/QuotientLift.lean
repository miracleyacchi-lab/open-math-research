import FastBinaryTangent
namespace RectangularH3.QuotientBinary
open scoped BigOperators
abbrev F := ZMod 2
abbrev AB (a b : Nat) := Fin a × Fin b
abbrev W (a b : Nat) := AB a b → F
abbrev H (r : Nat) := Fin r → F
abbrev Q (e : Nat) := Fin e → F

def pairMap {a b r : Nat} (x : Fin r → Fin a → F) (y : Fin r → Fin b → F)
    (w : H r) (s : AB a b) : F := ∑ t : Fin r, x t s.1 * y t s.2 * w t

def firstArms {a b c r : Nat}
    (x : Fin r → Fin a → F) (y : Fin r → Fin b → F) (z : Fin r → Fin c → F)
    (u : Fin r → Fin a → F) (v : Fin r → Fin b → F) (k : Fin c) (ij : AB a b) : F :=
  ∑ t : Fin r, (u t ij.1 * (y t ij.2 * z t k) + x t ij.1 * (v t ij.2 * z t k))

/-- The quotient certificate checks only the first two arms; the entire
third arm is recovered by a single pair-space certificate, reused at each k. -/
theorem grid_of_checked_quotient {a b c r e : Nat} (hpos : 0 < a*b*c)
    (x : Fin r → Fin a → F) (y : Fin r → Fin b → F) (z : Fin r → Fin c → F)
    (K : W a b →ₗ[F] Q e)
    (hker : ∀ P : W a b, K P = 0 → ∃ w : H r, pairMap x y w = P)
    (hproj : ∀ T : Fin c → Q e,
      ∃ u v, ∀ k, K (firstArms x y z u v k) = T k) :
    GridSpan a b c r := by
  apply grid_of_mod_tangent_of_modulus_le (p := 2) (by omega) x y z
  intro T
  let S : Fin c → W a b := fun k ij => T (ij.1,ij.2,k)
  obtain ⟨u,v,huv⟩ := hproj (fun k => K (S k))
  have hw : ∀ k : Fin c, ∃ w : H r,
      pairMap x y w = S k - firstArms x y z u v k := by
    intro k
    apply hker
    rw [map_sub,huv,sub_self]
  choose w hw using hw
  refine ⟨fun (t,l) => match l with
    | .inl i => u t i
    | .inr (.inl j) => v t j
    | .inr (.inr k) => w k t, ?_⟩
  ext ⟨i,j,k⟩
  rw [tangentMatrix_action]
  simp only
  rw [Finset.sum_add_distrib]
  change firstArms x y z u v k (i,j) + (∑ t : Fin r, x t i * (y t j * w k t)) = T (i,j,k)
  have hh : (∑ t : Fin r, x t i * (y t j * w k t)) = pairMap x y (w k) (i,j) := by
    simp [pairMap,mul_assoc]
  rw [hh,hw]
  change firstArms x y z u v k (i,j) + (S k (i,j) - firstArms x y z u v k (i,j)) = S k (i,j)
  abel

#print axioms grid_of_checked_quotient
end RectangularH3.QuotientBinary
