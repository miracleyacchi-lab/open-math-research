import ActualDiff28
import BilBoth28

/-! At parameter zero, opposing radial rows are the literal third-arm
constraints on a common set of slots. The own-plane pivot kills the
complement. No implicit transversality assertion enters. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open OneSided
open scoped BigOperators
variable {m l : ℕ} {P A C : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

variable (F : Probes ℂ A (P → ℂ) C) (a b c d : A)
    (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ)
    (y Y : Fin m → P → ℂ) (Z W : Fin m → C) (S : Fin l → C)

omit [Fintype P] [DecidableEq P] in
theorem straight (H : Annihilates F (tilted a b c t u 0) y Z) :
    Annihilates F (fun i => a+t i • b) y Z := by
  have he : tilted a b c t u 0 = fun i => a+t i • b := by funext i; simp [tilted]
  rw [←he]
  exact H

theorem own_plane (hi : Function.Injective t) (hm : 0<m) (hY : Bilateral t z u Y y)
    (H : Annihilates F (tilted c d a t u 0) Y W) (i : Fin m) (p : P → ℂ) :
    F c p (W i)=0 ∧ F d p (W i)=0 := by
  have hp := plane_pivot F hi (straight F c d a t u Y W H) i
  have he (x : A) (hx : ∀ j, F x (Y j) (W i)=0) : F x p (W i)=0 := by
    have hw := separates_middle t z u Y y hY hm
      (fun q => F x (pAxis q) (W i)) (fun j => (swap_apply F x _ _).symm.trans (hx j))
    rw [swap_apply,hw]
    simp [sharedDot]
  exact ⟨he c (fun j => (hp j).2),he d (fun j => (hp j).1)⟩

def form (r : Fin l) (p : P) := F c (pAxis p) (S r)

theorem radial_form (p : P → ℂ) (r : Fin l) : read p (form F c S r)=F c p (S r) :=
  (swap_apply F _ _ _).symm

theorem sample_form (hZ : ∀ i, Z i=W i+∑ r, z i r • S r) (i : Fin m) (p : P → ℂ)
    (h : F c p (W i)=0) :
    sample (z i) p (form F c S) = F c p (Z i) := by
  simp only [sample,radial_form,hZ,map_add,h,zero_add,map_sum,map_smul,smul_eq_mul]

theorem slots_zero (hi : Function.Injective t) (hm : 0<m)
    (hy : Bilateral t z u y Y) (hY : Bilateral t z u Y y)
    (hZ : ∀ i, Z i=W i+∑ r, z i r • S r)
    (H : Annihilates F (tilted a b c t u 0) y Z)
    (K : Annihilates F (tilted c d a t u 0) Y W)
    (E : Extra F c t u y Z) :
    (∀ r p, F c p (S r)=0 ∧ F d p (S r)=0) ∧
    (∀ i p, F c p (W i)=0 ∧ F d p (W i)=0) := by
  have hp := own_plane F a c d t z u y Y W hi hm hY K
  have hc (i) (p) := sample_form F c z Z W S hZ i p (hp i p).1
  have hd (i) (p) := sample_form F d z Z W S hZ i p (hp i p).2
  obtain ⟨w,hw⟩ := E
  have hr (r i) : read (Y i) (form F c S r)+t i*read (Y i) (form F d S r)=0 := by
    rw [radial_form,radial_form]
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      using (straight F c d a t u Y W K).armC i (S r)
  obtain ⟨hf,hg,_⟩ := hy (form F c S) (form F d S) w hr
    (fun i => (hc i _).trans (H.armA i c)) (fun i => (hd i _).trans (H.armA i d))
    (fun i j => by rw [hc,hw])
  refine ⟨fun r p => ?_,hp⟩
  rw [←radial_form F c S p r,←radial_form F d S p r,hf,hg]
  simp [read]

#print axioms own_plane
#print axioms slots_zero
end
end RectangularH3.Four.Bins.Shape.Opposite
