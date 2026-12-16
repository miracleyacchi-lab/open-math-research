import FlexCode29

namespace RectangularH3.Four.Bins.Flex.Order
noncomputable section
open scoped BigOperators
open Shape (read Projection value test added)
variable {b k l m D J : ℕ}
variable (S : Order k l m J) (H : Flex b k l m D J) (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ)
    (hi : Function.Injective t)

def leak [NeZero m] (j : Fin (J+2)) (i : Fin m) (p : Fin k) : ℂ :=
  if j.val=J+1 then (col t i 0)⁻¹ * read (S.middle H t i) (S.voice p) else 0

variable [NeZero m]

theorem perturb (h : Interpolates k (J+2) t z) :
    ∃ r : ℂ, r≠0 ∧ ∀ v : Cell k l → ℂ,
      (∀ (j : Fin (J+2)) (i : Fin m),
        test (z i) (fun p => value m l j.val (t i) p + r * S.leak H t j i p) v=0) → v=0 := by
  let L : (Cell k l → ℂ) →ₗ[ℂ] ((Fin (J+2) × Fin m) → ℂ) :=
    LinearMap.pi (fun ji => test (z ji.2) (value m l ji.1.val (t ji.2)))
  let M : (Cell k l → ℂ) →ₗ[ℂ] ((Fin (J+2) × Fin m) → ℂ) :=
    LinearMap.pi (fun ji => test (z ji.2) (S.leak H t ji.1 ji.2))
  have hL (v) (hv : L v=0) : v=0 := h v (fun j i => congrFun hv (j,i))
  obtain ⟨r,hr,hr'⟩ := OneSided.Many.Symmetric.pencil (I:=Cell k l) LinearMap.id
    (fun _ _ eq => eq) L M hL
  refine ⟨r,hr,?_⟩
  intro v hv
  apply hr' v
  funext ⟨j,i⟩
  exact (added _ _ _ _ _).symm.trans (hv j i)



def code (r : ℂ) : Projection (S.Seat b) k :=
  fun a p => if a=0 then S.arm H t (J+1) p + r • S.voice p else S.arm H t J p

include hi in
theorem code_direct (r : ℂ) (i : Fin m) (p : Fin k) :
    read (S.middle H t i) (S.code H t r 0 p) =
      col t i 0 * value m l (J+1) (t i) p + r * read (S.middle H t i) (S.voice p) := by
  rw [← S.active H t hi (J+1) (Or.inl rfl)]
  rw [code,if_pos rfl]
  simp only [Shape.read,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

include hi in
theorem code_other (r : ℂ) (i : Fin m) (p : Fin k) :
    read (S.middle H t i) (S.code H t r 1 p) = col t i 0 * value m l J (t i) p := by
  rw [code,if_neg (by decide : (1:Fin 2)≠0)]
  exact S.active H t hi J (Or.inr rfl) p i

include hi in
theorem code_deriv (r : ℂ) (j : Fin J) (x : ℂ) (p : Fin k) :
    S.extract H t j x (S.code H t r 0 p) =
      (r*x^(S.size-width k l m (S.σ j).val)) * value m l (S.σ j).val x p := by
  have he : S.extract H t j x (S.code H t r 0 p) =
      S.extract H t j x (S.arm H t (J+1) p) + r*S.extract H t j x (S.voice p) := by
    rw [code,if_pos rfl]
    simp only [extract,Shape.read,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [he,S.silent H t hi,S.voice_eval H t hi,zero_add,mul_assoc]


#print axioms perturb
#print axioms code_direct
#print axioms code_deriv
end
end RectangularH3.Four.Bins.Flex.Order
