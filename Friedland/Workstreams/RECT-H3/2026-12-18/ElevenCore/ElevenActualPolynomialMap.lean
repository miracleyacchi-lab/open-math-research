import ElevenJointGlobalTangent

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

def variedProduct (n r : I → ℕ)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r) (z : ℂ)
    (s : I) (j : Fin (r s)) : BlockAmbient n :=
  fun t => pureCoordinates (a s j + z • (d.2 s j).1)
    ((blockInsert (fun t => n t) s (pureCoordinates (fun _ => 0) (b s j)) t |> fun _ =>
      if h : t = s then h.symm ▸ b s j else 0) + z • (d.2 s j).2 t)

def actualPolynomialIncidence (n r : I → ℕ)
    (F : ∀ t, Ambient (n t) →ₗ[ℂ] V t)
    (a : ∀ s, Fin (r s) → Fin 8 → ℂ)
    (b : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (d : GlobalVariation (V := V) n r) (z : ℂ)
    (s : I) (j : Fin (r s)) :=
  (globalQuotient n F + z • d.1) (variedProduct n r a b d z s j)

theorem polynomial_linear_expansion
    {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    (F G : A →ₗ[ℂ] B) (p q r : A) (z : ℂ) :
    (F + z • G) (p + z • q + (z*z) • r) =
      F p + z • (G p + F q) +
      (z*z) • (F r + G q) + (z*z*z) • G r := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_add, smul_smul]
  module

#print axioms polynomial_linear_expansion
end RectangularH3.ElevenCore
