import BinSignals28
import SymPencil28

/-! A single parameter suffices to realize every direct and derivative
bin at once. Only the final direct bin is perturbed. -/
namespace RectangularH3.Four.Bins.Shape
noncomputable section
open scoped BigOperators
variable {b k l m D J : ℕ}

def test (z : Fin l → ℂ) (u : Fin k → ℂ) : (Cell k l → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ x, u x.1 * z x.2 * v x
  map_add' := by
    intro v w
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem scaled (z : Fin l → ℂ) (u : Fin k → ℂ) (r : ℂ) (v : Cell k l → ℂ) :
    test z (fun p => r*u p) v=r*test z u v := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_assoc]

theorem added (z : Fin l → ℂ) (u u' : Fin k → ℂ) (r : ℂ) (v : Cell k l → ℂ) :
    test z (fun p => u p+r*u' p) v=test z u v+r*test z u' v := by
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]

variable (H : Shape b k l m D J) (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hi : Function.Injective t)

def leak [NeZero m] (j : Fin (J+2)) (i : Fin m) (p : Fin k) : ℂ :=
  if j.val=J+1 then (col t i 0)⁻¹ * read (H.middle t i) (voice p) else 0

variable [NeZero m]

theorem perturb (h : Interpolates k (J+2) t z) :
    ∃ r : ℂ, r≠0 ∧ ∀ v : Cell k l → ℂ,
      (∀ (j : Fin (J+2)) (i : Fin m),
        test (z i) (fun p => value m l j.val (t i) p + r * H.leak t j i p) v=0) → v=0 := by
  let L : (Cell k l → ℂ) →ₗ[ℂ] ((Fin (J+2) × Fin m) → ℂ) :=
    LinearMap.pi (fun ji => test (z ji.2) (value m l ji.1.val (t ji.2)))
  let M : (Cell k l → ℂ) →ₗ[ℂ] ((Fin (J+2) × Fin m) → ℂ) :=
    LinearMap.pi (fun ji => test (z ji.2) (H.leak t ji.1 ji.2))
  have hL (v) (hv : L v=0) : v=0 := h v (fun j i => congrFun hv (j,i))
  obtain ⟨r,hr,hr'⟩ := OneSided.Many.Symmetric.pencil (I:=Cell k l) LinearMap.id
    (fun _ _ eq => eq) L M hL
  refine ⟨r,hr,?_⟩
  intro v hv
  apply hr' v
  funext ⟨j,i⟩
  exact (added _ _ _ _ _).symm.trans (hv j i)

abbrev Projection (P : Type*) (k : ℕ) := Fin 2 → Fin k → P → ℂ

def code (r : ℂ) : Projection (Seat b k l m J) k :=
  fun a p => if a=0 then H.arm t (J+1) p + r • voice p else H.arm t J p

include hi in
theorem code_direct (r : ℂ) (i : Fin m) (p : Fin k) :
    read (H.middle t i) (H.code t r 0 p) =
      col t i 0 * value m l (J+1) (t i) p + r * read (H.middle t i) (voice p) := by
  rw [← H.arm_eval t hi (J+1) (by have := H.initial_room.2.1;omega)]
  rw [code,if_pos rfl]
  simp only [read,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

include hi in
theorem code_other (r : ℂ) (i : Fin m) (p : Fin k) :
    read (H.middle t i) (H.code t r 1 p) = col t i 0 * value m l J (t i) p := by
  rw [code,if_neg (by decide : (1:Fin 2)≠0)]
  exact H.arm_eval t hi J H.initial_room.2.2 p i

include hi in
theorem code_deriv (r : ℂ) (j : Fin J) (x : ℂ) (p : Fin k) :
    H.extract t j x (H.code t r 0 p) =
      (r*x^slack k l m j.val) * value m l j.val x p := by
  have he : H.extract t j x (H.code t r 0 p) =
      H.extract t j x (H.arm t (J+1) p) + r*H.extract t j x (voice p) := by
    rw [code,if_pos rfl]
    simp only [extract,read,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [he,H.arm_silent t hi,H.voice_eval t hi,zero_add,mul_assoc]

#print axioms perturb
#print axioms code_direct
#print axioms code_deriv
end
end RectangularH3.Four.Bins.Shape
