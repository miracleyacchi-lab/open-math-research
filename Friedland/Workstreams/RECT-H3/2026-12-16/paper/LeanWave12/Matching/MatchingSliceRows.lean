import PacketReceiver

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet

noncomputable section
variable {a b c r : ℕ}

def thirdLimit (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c) :
    Submodule ℂ (Ambient a b c) :=
  limitRows fun e => tangentRows x y (z+e • V)

theorem owner_left (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (s : Fin r) (u : Coords a) :
    box u (y s) (z s) ∈ thirdLimit x y z V := by
  refine leading_mem (w:=box u (y s) (V s)) fun e _ => ?_
  have H := first_mem x y (z+e • V) s u
  have hE : box u (y s) ((z+e • V) s) = box u (y s) (z s)+e • box u (y s) (V s) := by
    funext p
    simp only [box,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rwa [hE] at H

theorem owner_right (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (s : Fin r) (v : Coords b) :
    box (x s) v (z s) ∈ thirdLimit x y z V := by
  refine leading_mem (w:=box (x s) v (V s)) fun e _ => ?_
  have H := middle_mem x y (z+e • V) s v
  have hE : box (x s) v ((z+e • V) s) = box (x s) v (z s)+e • box (x s) v (V s) := by
    funext p
    simp only [box,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rwa [hE] at H

theorem ordinary (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (s : Fin r) (w : Coords c) :
    box (x s) (y s) w ∈ thirdLimit x y z V :=
  constant_mem fun e _ => last_mem x y (z+e • V) s w

/-- Exact crossing before division. Both summands are literal tangent
arms, and the same perturbation is used for all slices. -/
theorem crossed (x : ListOf r a) (y : ListOf r b) (z V : ListOf r c)
    (i j : Fin r) (w : Coords c) (s : ℂ) (hs : s≠0) (hz : z i=z j)
    (hV : V i-V j=s • w) :
    box (x i) (y j) w ∈ thirdLimit x y z V := by
  refine constant_mem fun e he => ?_
  have h := (tangentRows x y (z+e • V)).sub_mem
    (middle_mem x y (z+e • V) i (y j)) (first_mem x y (z+e • V) j (x i))
  have H : box (x i) (y j) ((z+e • V) i)-box (x i) (y j) ((z+e • V) j)
      = (e*s) • box (x i) (y j) w := by
    funext p
    have hv := congrFun hV p.2.2
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hv
    simp only [box,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz]
    calc
      _ = x i p.1 * (y j p.2.1 * (e*(V i p.2.2-V j p.2.2))) := by ring
      _ = _ := by rw [hv]; ring
  rw [H] at h
  simpa only [inv_smul_smul₀ (mul_ne_zero he hs)] using
    (tangentRows x y (z+e • V)).smul_mem (e*s)⁻¹ h

#print axioms owner_left
#print axioms crossed
end
end RectangularH3.Boundary.Matching
