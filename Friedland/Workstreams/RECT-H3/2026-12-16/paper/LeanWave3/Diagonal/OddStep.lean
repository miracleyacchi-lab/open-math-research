import OddParam
import OddCore
import OddPair
namespace RectangularH3.ShortJoint
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {b k c : ℕ}
abbrev OA := SharedV
abbrev OO := SharedLabel
abbrev ON := Fin
abbrev OD (c : ℕ) := Fin c ⊕ Bool
abbrev Vars (b k c : ℕ) :=
  (OO b k × OA k) ⊕ ((OO b k ⊕ Fin b) × (Fin b ⊕ OD c))

def stepX : OO b k → OA k → MvPolynomial (Vars b k c) ℂ := fun t i => X (.inl (t,i))
def stepY : OO b k ⊕ Fin b → Fin b → MvPolynomial (Vars b k c) ℂ :=
  fun t j => X (.inr (t,.inl j))
def stepZ : OO b k ⊕ Fin b → OD c → MvPolynomial (Vars b k c) ℂ :=
  fun t l => X (.inr (t,.inr l))
def stepP : Fin b → Bool → MvPolynomial (Vars b k c) ℂ := fun h e => C (graph e h)
def coords (x : OO b k → OA k → ℂ) (y : OO b k ⊕ Fin b → Fin b → ℂ)
    (z : OO b k ⊕ Fin b → OD c → ℂ) : Vars b k c → ℂ :=
  Sum.elim (fun (t,i) => x t i) (fun (t,l) => l.elim (y t) (z t))
@[simp] theorem stepX_coords (x : OO b k → OA k → ℂ) (y) (z : OO b k ⊕ Fin b → OD c → ℂ) :
    ev (coords x y z) stepX = x := by funext t i; simp [ev,coords,stepX]
@[simp] theorem stepY_coords (x : OO b k → OA k → ℂ) (y) (z : OO b k ⊕ Fin b → OD c → ℂ) :
    ev (coords x y z) stepY = y := by funext t i; simp [ev,coords,stepY]
@[simp] theorem stepZ_coords (x : OO b k → OA k → ℂ) (y) (z : OO b k ⊕ Fin b → OD c → ℂ) :
    ev (coords x y z) stepZ = z := by funext t i; simp [ev,coords,stepZ]
@[simp] theorem stepP_eval (p : Vars b k c → ℂ) :
    ev p stepP = (fun h e => graph e h) := by funext h e; simp [ev,stepP]

theorem local_reindex {H I J O N J' : Type} [Fintype O] [Fintype N]
    (R : J ≃ J') (x : O → H → ℂ) (y : O ⊕ N → I → ℂ) (z : O ⊕ N → J' → ℂ)
    (h : LocalSpan x y z) :
    LocalSpan x y (fun t l => z t (R l)) := by
  intro T
  obtain ⟨u,v,w,hw⟩ := h (fun i j l => T i j (R.symm l))
  refine ⟨u,v,fun t l => w t (R l),?_⟩
  intro i j l
  simpa using hw i j (R l)

theorem global_of_core (hb : 2 ≤ b) (R : OD c ≃ OC b k)
    (hA : ∃ x : OO b k → OA k → ℂ, ∃ y : OO b k ⊕ Fin b → Fin b → ℂ,
      ∃ z : OO b k ⊕ Fin b → OD c → ℂ, LocalSpan x y z) :
    ∃ x : OO b k → OA k → ℂ, ∃ y : OO b k ⊕ Fin b → Fin b → ℂ,
      ∃ z : OO b k ⊕ Fin b → OD c → ℂ,
      ∀ T : OA k ⊕ Bool → Fin b → OD c → ℂ,
        ∃ u : OO b k ⊕ Fin b → OA k ⊕ Bool → ℂ,
        ∃ v : OO b k ⊕ Fin b → Fin b → ℂ,
        ∃ w : OO b k ⊕ Fin b → OD c → ℂ, ∀ i j l,
          T i j l = ∑ t, (u t i * (y t j * z t l) +
            gluedX x (fun h e => graph e h) t i * (v t j * z t l + y t j * w t l)) := by
  have ha : ∃ p, LocalSpan (ev p (stepX (b:=b) (k:=k) (c:=c))) (ev p stepY) (ev p stepZ) := by
    obtain ⟨x,y,z,h⟩ := hA
    exact ⟨coords x y z,by simpa using h⟩
  have hp : ∃ p : Vars b k c → ℂ, LocalSpan (ev p stepP)
      (swapLabels (ev p stepY)) (swapLabels (ev p stepZ)) := by
    let π := finRotate b
    let y := pairY (k := k) π
    let z := fun t l => pairZ (k := k) t (R l)
    refine ⟨coords (fun _ _ => 0) (swapLabels y) (swapLabels z),?_⟩
    simp only [stepP_eval,stepY_coords,stepZ_coords]
    have sY : swapLabels (swapLabels y) = y := by funext t; cases t <;> rfl
    have sZ : swapLabels (swapLabels z) = z := by funext t; cases t <;> rfl
    rw [sY,sZ]
    exact local_reindex R _ _ _ (pair_slot π (rotate_no_fix hb))
  obtain ⟨p,ha,hp⟩ := lm_joint stepX stepP stepY stepZ ha hp
  refine ⟨ev p stepX,ev p stepY,ev p stepZ,?_⟩
  rw [stepP_eval] at hp
  exact glue_sum _ _ _ _ ha hp
#print axioms global_of_core
end
end RectangularH3.ShortJoint
