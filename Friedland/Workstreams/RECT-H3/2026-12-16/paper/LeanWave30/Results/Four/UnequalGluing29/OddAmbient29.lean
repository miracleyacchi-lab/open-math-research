import OddFrame29
import ActualGrid28

/-! Consume a completed ambient test by the genuine conormal arms.
No independence of a quotient chosen at two different parameter points is used. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open OneSided
open scoped BigOperators
variable {m n l c : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

abbrev Tensor (P : Type*) (c : ℕ) := Probes ℂ First (P → ℂ) (Fin c → ℂ)

variable (F : Tensor P c) (a b d g : First)
    (t : Fin m → ℂ) (T : Fin n → ℂ) (u v : ℕ)
    (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ)
    (Z : Fin m → Fin c → ℂ) (W : Fin n → Fin c → ℂ)

theorem samples_form (p : P → ℂ) (x : Fin c → ℂ) :
    sample x p (form F d pAxis)=F d p x := by
  have h := congrArg (F d p) (p_expand x)
  simp only [sample,radial_form]
  simpa only [map_sum,map_smul,smul_eq_mul] using h.symm

theorem covered (hiT : Function.Injective T) (hn : 0<n)
    (hz : Complete t T Z W u y Y)
    (z' : Fin n → Fin l → ℂ) (hw : Dual T t z' v Y y)
    (H : Annihilates F (tilted a b d t u 0) y Z)
    (K : Annihilates F (tilted d g a T v 0) Y W)
    (E : Extra F d t u y Z)
    (p : P → ℂ) (x : Fin c → ℂ) :
    F d p x=0 ∧ F g p x=0 := by
  have hp (i : Fin n) (q : P → ℂ) : F d q (W i)=0 ∧ F g q (W i)=0 := by
    have h := plane_pivot F hiT (straight F d g a T v Y W K) i
    have he (w : First) (hx : ∀ j, F w (Y j) (W i)=0) : F w q (W i)=0 := by
      have hk := separates T t z' Y v y hw hn
        (fun r => F w (pAxis r) (W i)) (fun j => (swap_apply F w _ _).symm.trans (hx j))
      rw [swap_apply,hk]
      simp [sharedDot]
    exact ⟨he d (fun j => (h j).2),he g (fun j => (h j).1)⟩
  obtain ⟨A,hA⟩ := E
  have hr (r i) : read (Y i) (form F d pAxis r)+T i*read (Y i) (form F g pAxis r)=0 := by
    rw [radial_form,radial_form]
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      using (straight F d g a T v Y W K).armC i (pAxis r)
  obtain ⟨h₀,h₁,_⟩ := hz (form F d pAxis) (form F g pAxis) A hr
    (fun i => (samples_form F d _ _).trans (H.armA i d))
    (fun i => (samples_form F g _ _).trans (H.armA i g))
    (fun i j => by rw [samples_form,hA])
    (fun i q => by rw [samples_form,samples_form]; exact hp i q)
  rw [←samples_form F d,←samples_form F g,h₀,h₁]
  simp [sample,read]

#print axioms samples_form
#print axioms covered
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
