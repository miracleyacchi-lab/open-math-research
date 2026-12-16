import PacketLimit
import Mathlib.Tactic.Ring

/-!
# Actual affine tangent rows and the first radial limit

The third leg at j in the direction zᵢ minus the middle leg at i in
the direction yⱼ has the SAME crossed middle/third factors. This is
the cancellation responsible for the full-pivot mechanism.
-/

namespace RectangularH3.Packet

noncomputable section

abbrev Coords (n : ℕ) := Fin n → ℂ
abbrev ListOf (r n : ℕ) := Fin r → Coords n
abbrev Ambient (a b c : ℕ) := (Fin a × Fin b × Fin c) → ℂ

variable {a b c r : ℕ}

def box (x : Coords a) (y : Coords b) (z : Coords c) : Ambient a b c :=
  fun p => x p.1 * (y p.2.1 * z p.2.2)

theorem box_add (x x' : Coords a) (y : Coords b) (z : Coords c) :
    box (x + x') y z = box x y z + box x' y z := by
  funext p
  simp only [box, Pi.add_apply, add_mul]

theorem box_sub (x x' : Coords a) (y : Coords b) (z : Coords c) :
    box (x - x') y z = box x y z - box x' y z := by
  funext p
  simp only [box, Pi.sub_apply, sub_mul]

theorem box_smul (t : ℂ) (x : Coords a) (y : Coords b) (z : Coords c) :
    box (t • x) y z = t • box x y z := by
  funext p
  simp only [box, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The actual parametrization, with velocities u,v,w; no auxiliary rows. -/
def tang (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (u : ListOf r a) (v : ListOf r b) (w : ListOf r c) : Ambient a b c :=
  fun p => ∑ t, (u t p.1 * (y t p.2.1 * z t p.2.2) +
    x t p.1 * (v t p.2.1 * z t p.2.2) + x t p.1 * (y t p.2.1 * w t p.2.2))

def tangentRows (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) :
    Submodule ℂ (Ambient a b c) where
  carrier := {T | ∃ u v w, T = tang x y z u v w}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    funext p
    simp [tang]
  add_mem' := by
    rintro _ _ ⟨u,v,w,rfl⟩ ⟨u',v',w',rfl⟩
    refine ⟨u+u',v+v',w+w',?_⟩
    funext p
    simp only [Pi.add_apply, tang, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  smul_mem' := by
    rintro d _ ⟨u,v,w,rfl⟩
    refine ⟨d • u,d • v,d • w,?_⟩
    funext p
    simp only [Pi.smul_apply, tang, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)

theorem first_mem (i : Fin r) (u : Coords a) :
    box u (y i) (z i) ∈ tangentRows x y z := by
  refine ⟨fun t => if t = i then u else 0, 0, 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,ite_mul]

theorem middle_mem (i : Fin r) (v : Coords b) :
    box (x i) v (z i) ∈ tangentRows x y z := by
  refine ⟨0, fun t => if t = i then v else 0, 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,ite_mul,mul_ite]

theorem last_mem (i : Fin r) (w : Coords c) :
    box (x i) (y i) w ∈ tangentRows x y z := by
  refine ⟨0, 0, fun t => if t = i then w else 0, ?_⟩
  funext p
  simp [tang,box,ite_apply,mul_ite]

def radial (V : ListOf r a) : Submodule ℂ (Ambient a b c) :=
  limitRows (fun δ => tangentRows (x + δ • V) y z)

/-- The entire original tangent image, not just its first legs, survives. -/
theorem base_le_radial (V : ListOf r a) :
    tangentRows x y z ≤ radial x y z V := by
  rintro _ ⟨u,v,w,rfl⟩
  refine leading_mem (w := tang V y z 0 v w) fun δ _ => ?_
  refine ⟨u,v,w,?_⟩
  funext p
  simp only [tang, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every nonzero radial parameter realizes the divided cross difference
as an actual linear combination of tangent columns. -/
theorem crossed_in_actual (V : ListOf r a) (i j : Fin r) (hx : x j = x i)
    (δ : ℂ) (hδ : δ ≠ 0) :
    box (V j - V i) (y j) (z i) ∈ tangentRows (x + δ • V) y z := by
  have h := (tangentRows (x + δ • V) y z).sub_mem
    (last_mem _ y z j (z i)) (middle_mem _ y z i (y j))
  rw [← box_sub, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hx,
    add_sub_add_left_eq_sub, ← smul_sub, box_smul] at h
  simpa only [inv_smul_smul₀ hδ] using (tangentRows (x + δ • V) y z).smul_mem δ⁻¹ h

theorem crossed_in_radial (V : ListOf r a) (i j : Fin r) (hx : x j = x i) :
    box (V j - V i) (y j) (z i) ∈ radial x y z V :=
  constant_mem (crossed_in_actual x y z V i j hx)

end

#print axioms base_le_radial
#print axioms crossed_in_actual
#print axioms crossed_in_radial

end RectangularH3.Packet
