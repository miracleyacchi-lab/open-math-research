import StationaryFourierReduction129

/-! The radial code data can be given in the original coordinate basis
rather than as separately freely chosen Fourier coefficients. Both
syntheses are invertible and the order of the two sums can be swapped. -/
namespace RectangularH3.StationaryFourier129
open scoped BigOperators
variable {F : Type*} [Field F] {p q : ℕ}

theorem synthTwo_flip (xi zeta : F) (x : Fin p → Fin q → F) (a : Fin p) (j : Fin q) :
    synthTwo xi zeta x a j = synth zeta (fun i => synth xi (fun k => x k i) a) j := by
  simp only [synthTwo,synth,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Support restriction in the second frequency, even when the code
vectors a_i are specified in the original first-coordinate basis. -/
theorem physical_radial_iff {xi zeta : F}
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (D : Finset (Fin q)) (v : Fin p → Fin q → F) :
    (∃ x : Fin p → Fin q → F, ∀ a j,
      synthTwo xi zeta v a j=∑ i∈D, charAt zeta i j*x a i) ↔
        ∀ k i, i ∉ D → v k i=0 := by
  simp only [synthTwo_flip]
  rw [radial_support_iff hzeta]
  constructor
  · intro h k i hi
    have he : synth xi (fun k => v k i) = synth xi (fun _ => 0) := by
      funext a
      rw [h a i hi]
      simp [synth]
    exact congrFun ((synth_bijective hxi).1 he) k
  · intro h a i hi
    have he : (fun k => v k i) = (fun _ => 0) := funext fun k => h k i hi
    rw [he]
    simp [synth]

theorem physical_last_iff {xi zeta : F}
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (w : Fin p → F) (h z v : Fin p → Fin q → F) :
    (∀ a j, synthTwo xi zeta v a j = synthTwo xi zeta h a j -
      synth xi (fun k => w k*synth zeta (z k) j) a) ↔
      ∀ k i, v k i=h k i-w k*z k i := by
  have hh (a : Fin p) (j : Fin q) :
      synthTwo xi zeta (fun k i => h k i-w k*z k i) a j =
        synthTwo xi zeta h a j - synth xi (fun k => w k*synth zeta (z k) j) a := by
    simp only [synthTwo, synth_sub, synth_scale]
  simp only [←hh]
  constructor
  · intro he k i
    exact congrFun (congrFun ((synthTwo_bijective hxi hzeta).1
      (funext fun a => funext fun j => he a j)) k) i
  · intro he a j
    rw [show v = (fun k i => h k i-w k*z k i) from funext fun k => funext (he k)]

/-- Column-specific last-coordinate factors need not be shared:
they are absorbed by the respective nonzero scaling. -/
theorem last_normalize {beta x y z : F} (hbeta : beta≠0) :
    beta*x=y-z ↔ x=beta⁻¹*y-beta⁻¹*z := by
  rw [← mul_sub]
  constructor
  · intro h
    rw [←h,←mul_assoc,inv_mul_cancel₀ hbeta,one_mul]
  · intro h
    rw [h,←mul_assoc,mul_inv_cancel₀ hbeta,one_mul]

/-- Full Cycles §2 interface with main and last expressed in the
original first-coordinate basis, after the separate beta factors have
been absorbed. The supplied physical chart must realize these rows. -/
theorem physical_chart_iff [NeZero p] [NeZero q] {xi zeta : F}
    (hx : xi^p=1) (hz : zeta^q=1)
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (u : F) (w : Fin p → F) (I : Finset (Fin p)) (D : Finset (Fin q))
    (h z v : Fin p → Fin q → F) :
    ((∀ a j, pivot xi zeta u a j*synthTwo xi zeta h a j = synthTwo xi zeta z a j) ∧
      (∀ a j, synthTwo xi zeta v a j = synthTwo xi zeta h a j -
        synth xi (fun k => w k*synth zeta (z k) j) a) ∧
      (∀ k, k ∉ I → ∀ j, synth zeta (z k) j=0) ∧
      (∃ x : Fin p → Fin q → F, ∀ a j,
        synthTwo xi zeta v a j=∑ i∈D, charAt zeta i j*x a i)) ↔
    ((∀ k i, h k i=u*h (k-1) (i-1)+z k i) ∧
      (∀ k i, v k i=h k i-w k*z k i) ∧
      (∀ k, k ∉ I → ∀ i, z k i=0) ∧
      (∀ k i, i ∉ D → v k i=0)) := by
  rw [main_iff_recurrence hx hz hxi hzeta, physical_last_iff hxi hzeta,
    source_support_iff hzeta, physical_radial_iff hxi hzeta]

#print axioms physical_chart_iff
#print axioms synthTwo_flip
#print axioms physical_radial_iff
#print axioms physical_last_iff
#print axioms last_normalize
end RectangularH3.StationaryFourier129
