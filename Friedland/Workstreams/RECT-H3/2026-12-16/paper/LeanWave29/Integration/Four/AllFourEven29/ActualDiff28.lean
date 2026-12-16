import BilCore28
import GConormal

/-! Completed derivatives are literal consequences at every nonzero
parameter, diagonal included. The quotient here merely encodes existence
of the uneliminated auxiliary variables of Bilateral. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open OneSided
open scoped BigOperators
variable {m : ℕ} {P A C : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

def tilted (a b c : A) (t : Fin m → ℂ) (u : ℕ) (e : ℂ) (i : Fin m) :=
  a+t i • b+(e*(t i)^u) • c

variable (F : Probes ℂ A (P → ℂ) C) (a b c : A)
    (t : Fin m → ℂ) (u : ℕ) (y : Fin m → P → ℂ) (Z : Fin m → C)

theorem diff_honest (e : ℂ) (he : e≠0) (hi : Function.Injective t)
    (H : Annihilates F (tilted a b c t u e) y Z) (i j : Fin m) :
    diff u (t j) (t i) * F c (y j) (Z i) = -e⁻¹ * F b (y j) (Z i) := by
  by_cases h : j=i
  · subst j
    rw [H.armA i c,H.armA i b,mul_zero,mul_zero]
  have hn := hi.ne h
  have hj := H.armC j (Z i)
  have hh := H.armB i (y j)
  simp only [tilted,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hj hh
  rw [diff_eq u _ _ hn]
  have hne := sub_ne_zero.mpr hn
  field_simp
  linear_combination hj-hh

variable [Fintype P]
def Extra : Prop :=
  ∃ W : Fin m → P → ℂ, ∀ i j,
    diff u (t j) (t i) * F c (y j) (Z i) = read (y j) (W i)

theorem extra_honest [DecidableEq P] (e : ℂ) (he : e≠0) (hi : Function.Injective t)
    (H : Annihilates F (tilted a b c t u e) y Z) : Extra F c t u y Z := by
  refine ⟨fun i p => -e⁻¹ * F b (pAxis p) (Z i),?_⟩
  intro i j
  rw [diff_honest F a b c t u y Z e he hi H]
  have hc : F b (y j) (Z i)=read (y j) (fun p => F b (pAxis p) (Z i)) :=
    swap_apply F b _ _
  rw [hc,read,read,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]

def observe : (P → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun w j := read (y j) w
  map_add' := by intros;funext j;simp [read,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro x v
    funext j
    simp only [read,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]

def trace (i : Fin m) : Probes ℂ A (P → ℂ) C →ₗ[ℂ] (Fin m → ℂ) where
  toFun G j := diff u (t j) (t i) * G c (y j) (Z i)
  map_add' := by intros;funext j;simp [mul_add]
  map_smul' := by intros;funext j;simp [mul_left_comm]

def completion : Probes ℂ A (P → ℂ) C →ₗ[ℂ]
    (Fin m → ((Fin m → ℂ) ⧸ LinearMap.range (observe y))) :=
  LinearMap.pi fun i => (LinearMap.range (observe y)).mkQ.comp (trace c t u y Z i)

theorem completion_iff : completion c t u y Z F=0 ↔ Extra F c t u y Z := by
  have same (i : Fin m) : completion c t u y Z F i=0 ↔
      ∃ w : P → ℂ, ∀ j, diff u (t j) (t i) * F c (y j) (Z i)=read (y j) w := by
    change (LinearMap.range (observe y)).mkQ (trace c t u y Z i F)=0 ↔ _
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ,LinearMap.mem_range]
    exact ⟨fun ⟨w,hw⟩ => ⟨w,fun j => congrFun hw.symm j⟩,fun ⟨w,hw⟩ => ⟨w,(funext hw).symm⟩⟩
  constructor
  · intro h
    exact Classical.axiomOfChoice (fun i => (same i).mp (congrFun h i))
  · rintro ⟨w,hw⟩
    exact funext fun i => (same i).mpr ⟨w i,hw i⟩

#print axioms diff_honest
#print axioms extra_honest
#print axioms completion_iff
end
end RectangularH3.Four.Bins.Shape.Opposite
