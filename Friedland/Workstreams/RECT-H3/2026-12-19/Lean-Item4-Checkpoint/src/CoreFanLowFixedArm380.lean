import CoreFanLowArcDeriv357

/-! In normalized mark coordinates, the low contact columns move
inside fixed tangent arms. Only the graph into their in-arm complement
counts as an auxiliary variable; the moving whole flag is shared. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped Topology
noncomputable section
variable {D Q V N : Type} [Fintype D] [Fintype Q] [Fintype V] [Fintype N] {k m p : ℕ}
local notation "U" => Fin m
local notation "P" => Fin p

private def leftMul380 {l n t : Type} [Fintype n] (M : Matrix l n ℂ) :
    Matrix n t ℂ →ₗ[ℂ] Matrix l t ℂ where
  toFun X := M * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def rightMul380 {l n t : Type} [Fintype n] (M : Matrix n t ℂ) :
    Matrix l n ℂ →ₗ[ℂ] Matrix l t ℂ where
  toFun X := X * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

def fanLowArmMotion380 (F : Matrix Q D ℂ) (z : Matrix P Q ℂ)
    (v : Matrix N Q ℂ) (C : Fin k → Matrix D U ℂ) (E : Fin k → Matrix D V ℂ) :
    (Matrix P N ℂ × (Fin k → Matrix V U ℂ)) →ₗ[ℂ] (Fin k → Matrix P U ℂ) :=
  LinearMap.pi fun i =>
    ((rightMul380 (v * (F * C i))).comp (LinearMap.fst _ _ _)) +
    ((leftMul380 (z * (F * E i))).comp
      ((LinearMap.proj i).comp (LinearMap.snd _ _ _)))

theorem fan_low_fixed_arm_derivative380
    (F : ℂ → Matrix Q D ℂ) (df : Matrix Q D ℂ)
    (z : Matrix P Q ℂ) (v : Matrix N Q ℂ)
    (C : Fin k → Matrix D U ℂ) (E : Fin k → Matrix D V ℂ)
    (b : ℂ → Matrix P N ℂ) (db : Matrix P N ℂ)
    (a : ℂ → Fin k → Matrix V U ℂ) (da : Fin k → Matrix V U ℂ)
    (hb0 : b 0=0) (ha0 : a 0=0)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (df i j) 0)
    (hb : ∀ i j, HasDerivAt (fun t => b t i j) (db i j) 0)
    (ha : ∀ l i j, HasDerivAt (fun t => a t l i j) (da l i j) 0)
    (incidence : ∀ l, ∀ᶠ t in 𝓝 (0:ℂ),
      (z + b t * v) * (F t * (C l + E l * a t l)) = 0) :
    ∀ l, z * (df * C l) + fanLowArmMotion380 (F 0) z v C E (db,da) l = 0 := by
  have hc (l : Fin k) (i : D) (j : U) :
      HasDerivAt (fun t => (C l + E l * a t l) i j) ((E l * da l) i j) 0 := by
    have h := fan_matrix_entry_deriv355 (fun _ : ℂ => E l) (fun t => a t l) 0 (da l)
      (fun i j => hasDerivAt_const 0 _) (ha l) i j
    simpa only [Matrix.zero_mul,zero_add,Matrix.add_apply,Matrix.zero_apply] using h.const_add (C l i j)
  have hz (i : P) (j : Q) :
      HasDerivAt (fun t => (z + b t * v) i j) ((db * v) i j) 0 := by
    have h := fan_matrix_entry_deriv355 b (fun _ : ℂ => v) db 0 hb
      (fun i j => hasDerivAt_const 0 _) i j
    simpa only [Matrix.mul_zero,add_zero,Matrix.add_apply,Matrix.zero_apply] using h.const_add (z i j)
  intro l
  have h := fan_low_incidence_derivative357 F (fun l t => C l + E l * a t l)
    (fun _ t => z + b t * v) df (fun l => E l * da l) (fun _ => db * v)
    hf hc (fun _ => hz) incidence l
  simp only [ha0,hb0,Pi.zero_apply,Matrix.mul_zero,Matrix.zero_mul,add_zero] at h
  change z * (df * C l) + (db * (v * (F 0 * C l)) + (z * (F 0 * E l)) * da l) = 0
  simpa only [Matrix.mul_assoc,add_comm] using h

#print axioms fan_low_fixed_arm_derivative380
end
end RectangularH3.FortyEight.SmallWide
