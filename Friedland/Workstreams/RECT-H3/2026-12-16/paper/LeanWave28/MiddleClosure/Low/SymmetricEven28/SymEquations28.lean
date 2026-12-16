import SymTrans28
import SymPencil28

/-! An augmented affine pencil of *linear* conormal equations. Its
additional rows have no parameter term and are genuine differential
consequences for every nonzero value of the parameter. -/
namespace RectangularH3.OneSided.Many.Symmetric
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P A C : Type*} [Fintype P] [DecidableEq P]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

abbrev FSpace (A P C : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C] :=
  Probes ℂ A (P → ℂ) C

abbrev Tests (m : ℕ) (A P C : Type*) :=
  (Labels P m × (A ⊕ (P → ℂ) ⊕ C)) ⊕ (Fin m × Option P)

def probe (x : A) (y : P → ℂ) (z : C) : FSpace A P C →ₗ[ℂ] ℂ where
  toFun F := F x y z
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def extraRow (e : A) (g : P → Fin m) (s : Option P → ℂ) (v : SharedVar P → ℂ)
    (Z : Labels P m → C) (d : Fin m) (i : Option P) : FSpace A P C →ₗ[ℂ] ℂ :=
  ∑ j, ((sharedV (mask g d v) j-sharedV (mask g d v) i)/(s j-s i)) •
    probe e (sharedRel (mask g d v) j) (Z (pick d i))

theorem extraRow_apply (e : A) (g : P → Fin m) (s : Option P → ℂ) (v : SharedVar P → ℂ)
    (Z : Labels P m → C) (d : Fin m) (i : Option P) (F : FSpace A P C) :
    extraRow e g s v Z d i F =
      markThird (mask g d v) s i (fun p => F e (pAxis p) (Z (pick d i))) := by
  rw [extraRow,LinearMap.sum_apply]
  unfold markThird
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (_ * ·) (swap_apply F e _ _)

def equations (a b e : A) (g : P → Fin m) (s : Option P → ℂ) (v : SharedVar P → ℂ)
    (Z : Labels P m → C) (z : ℂ) : FSpace A P C →ₗ[ℂ] (Tests m A P C → ℂ) :=
  LinearMap.pi fun t => t.elim
    (fun p => p.2.elim
      (fun x => probe x (middle g v p.1) (Z p.1))
      (fun bc => bc.elim
        (fun y => probe (tilted a b e s v z p.1) y (Z p.1))
        (fun u => probe (tilted a b e s v z p.1) (middle g v p.1) u)))
    (fun i => extraRow e g s v Z i.1 i.2)

variable (a b e : A) (g : P → Fin m) (s : Option P → ℂ) (v : SharedVar P → ℂ)
    (Z : Labels P m → C) (z : ℂ) (F : FSpace A P C)

theorem exact_equations : equations a b e g s v Z z F=0 ↔
    Annihilates F (tilted a b e s v z) (middle g v) Z ∧ Extra F e g s v Z := by
  constructor
  · intro h
    refine ⟨⟨fun j x => congrFun h (.inl (j,.inl x)),
      fun j y => congrFun h (.inl (j,.inr (.inl y))),
      fun j u => congrFun h (.inl (j,.inr (.inr u)))⟩,?_⟩
    intro d i
    rw [←extraRow_apply]
    exact congrFun h (.inr (d,i))
  · rintro ⟨h,hx⟩
    funext t
    rcases t with ⟨j,x|y|u⟩|⟨d,i⟩
    · exact h.armA j x
    · exact h.armB j y
    · exact h.armC j u
    · exact (extraRow_apply _ _ _ _ _ d i F).trans (hx d i)

theorem affine_equations :
    equations a b e g s v Z 0 F + z • ((equations a b e g s v Z 1 - equations a b e g s v Z 0) F) =
      equations a b e g s v Z z F := by
  funext t
  rcases t with ⟨j,x|y|u⟩|⟨d,i⟩ <;>
    simp [equations,probe,tilted] <;> ring

#print axioms exact_equations
#print axioms affine_equations
end
end RectangularH3.OneSided.Many.Symmetric
