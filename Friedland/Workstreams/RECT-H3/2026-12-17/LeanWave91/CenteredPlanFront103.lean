import CenteredGlobalFront101

namespace RectangularH3.Centered.AmbientCharge
open Matrix
noncomputable section
variable {a b c r : ℕ} {J : Type*} [Fintype J]

theorem pivot_mem_front
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s : Fin r → ℂ) (p : Packet.Plan J x f s) (q : J) :
    Packet.pivot y z f (p.eval q) (p.mid q) ∈ Packet.front x y z f s p := by
  classical
  apply (le_sup_right : LinearMap.range (Packet.pivotMap x y z f s p) ≤ _)
  let u : J → ℂ := Pi.single q 1
  refine ⟨u,?_⟩
  change (∑ k : J, u k • Packet.pivot y z f (p.eval k) (p.mid k)) = _
  rw [Finset.sum_eq_single q]
  · simp [u]
  · intro k _ h
    simp [u,Pi.single_eq_of_ne h]
  · simp [u]

/-- The incoming arm uses the sum of two actual contributions: middle
coordinates in the receiving owner span use the last arms; all other
coordinates supplied by donor middle columns use retained pivot rows. -/
theorem incoming_arm_mem
    (x : Packet.ListOf r a) (y : Packet.ListOf r b) (z : Packet.ListOf r c)
    (f : Packet.ListOf r a) (s : Fin r → ℂ) (p : Packet.Plan J x f s)
    (g : Fin a) (k : Fin r) {m n : ℕ}
    (own : Fin m → Fin r) (hown : ∀ i, x (own i) = Pi.single g 1)
    (don : Fin n → J) (hev : ∀ i, p.eval (don i)=k) (hk : f k = Pi.single g 1)
    (v : Packet.Coords b) (A : Fin m → ℂ) (B : Fin n → ℂ)
    (hv : v = (∑ i, A i • y (own i)) + (∑ i, B i • y (p.mid (don i)))) :
    Packet.box (Pi.single g 1) v (z k) ∈ Packet.front x y z f s p := by
  have hA : (∑ i, A i • Packet.box (Pi.single g 1) (y (own i)) (z k)) ∈
      Packet.front x y z f s p := by
    apply (Packet.front x y z f s p).sum_mem
    intro i _
    apply (Packet.front x y z f s p).smul_mem
    rw [←hown i]
    exact (le_sup_left : Packet.tangentRows x y z ≤ Packet.front x y z f s p)
      (Packet.last_mem x y z (own i) (z k))
  have hB : (∑ i, B i • Packet.box (Pi.single g 1) (y (p.mid (don i))) (z k)) ∈
      Packet.front x y z f s p := by
    apply (Packet.front x y z f s p).sum_mem
    intro i _
    apply (Packet.front x y z f s p).smul_mem
    simpa only [Packet.pivot,hev i,hk] using pivot_mem_front x y z f s p (don i)
  convert (Packet.front x y z f s p).add_mem hA hB using 1
  funext t
  simp only [Packet.box,hv,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  · exact Finset.sum_congr rfl fun _ _ => by ac_rfl

#print axioms incoming_arm_mem
end
end RectangularH3.Centered.AmbientCharge
