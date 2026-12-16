import OddSystem29
import OddPencils29

/-! Make the independent directional witnesses share a single pair
of middle families. Either count, number of slots and exponent can differ. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {l m n l' : ℕ} {P : Type*} [Fintype P]

def line {V : Type*} [AddCommGroup V] [Module ℂ V] (e : ℂ) (x y : V) := x+e • (y-x)

theorem read_line (e : ℂ) (y Y f : P → ℂ) :
    read (line e y Y) f=read y f + e * (read Y f-read y f) := by
  rw [line,lin_read]
  simp [read,sub_mul,Finset.sum_sub_distrib]

theorem sample_line (e : ℂ) (z : Fin l → ℂ) (y Y : P → ℂ) (f : Fin l → P → ℂ) :
    sample z (line e y Y) f=sample z y f+e*(sample z Y f-sample z y f) := by
  simp only [sample,read_line,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem line_app {I V : Type*} [AddCommGroup V] [Module ℂ V] (e : ℂ) (x y : I → V) (i : I) :
    line e x y i=line e (x i) (y i) := rfl

variable (t : Fin m → ℂ) (T : Fin n → ℂ) (z : Fin m → Fin l → ℂ)
    (u : ℕ) (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)
    (p : Fin m → P → ℂ) (q : Fin n → P → ℂ)
theorem middle_line (e : ℂ) (v : Input l m P) :
    matrix t T z u (line e y p) (line e Y q) v =
      matrix t T z u y Y v + e • ((matrix t T z u p q - matrix t T z u y Y) v) := by
  funext a
  rcases a with ⟨r,i⟩|i|i|⟨i,j⟩ <;>
    simp [matrix,coord_eval,row0_eval,row1_eval,line_app,read_line,sample_line] <;> ring

theorem merge (z' : Fin n → Fin l' → ℂ) (u' : ℕ)
    (h : Dual t T z u y Y) (h' : Dual T t z' u' q p) :
    ∃ (y' : Fin m → P → ℂ) (Y' : Fin n → P → ℂ), Dual t T z u y' Y' ∧ Dual T t z' u' Y' y' := by
  classical
  obtain ⟨e,he,he'⟩ := two (matrix t T z u y Y) (matrix t T z u p q)
    (matrix T t z' u' Y y) (matrix T t z' u' q p)
    ((dual_iff _ _ _ _ _ _).mp h) ((dual_iff _ _ _ _ _ _).mp h')
  exact ⟨line e y p,line e Y q,(dual_iff _ _ _ _ _ _).mpr
    (fun v hv => he v ((middle_line t T z u y Y p q e v).symm.trans hv)),
    (dual_iff _ _ _ _ _ _).mpr
    (fun v hv => he' v ((middle_line T t z' u' Y y q p e v).symm.trans hv))⟩

#print axioms middle_line
#print axioms merge
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
