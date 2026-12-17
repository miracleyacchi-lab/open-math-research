import StationaryFourierTransform129

/-! Cycles §2, after the actual ordinary-column pivots. This module
does not construct those physical charts, prove the cycle eliminator,
or claim stationary-arm rank. -/
namespace RectangularH3.StationaryFourier129
open scoped BigOperators
variable {F : Type*} [Field F] {p q : ℕ}

def pivot (xi zeta u : F) (a : Fin p) (j : Fin q) : F :=
  1-u*zeta^j.val*xi^a.val

/-- No elimination assumption is needed for these literal linear
equations. To solve them for a given source, the chart requires that
its specified pivot never vanish. -/
theorem pivotMap_bijective (xi zeta u : F)
    (hn : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0) :
    Function.Bijective (fun (x : Fin p → Fin q → F) a j => pivot xi zeta u a j*x a j) := by
  constructor
  · intro x y h
    funext a j
    exact mul_left_cancel₀ (hn a j) (congrFun (congrFun h a) j)
  · intro y
    refine ⟨fun a j => (pivot xi zeta u a j)⁻¹*y a j,?_⟩
    funext a j
    change pivot xi zeta u a j * ((pivot xi zeta u a j)⁻¹ * y a j) = y a j
    rw [←mul_assoc,mul_inv_cancel₀ (hn a j),one_mul]

theorem synthTwo_pivot [NeZero p] [NeZero q] {xi zeta : F}
    (hx : xi^p=1) (hz : zeta^q=1) (u : F) (h : Fin p → Fin q → F)
    (a : Fin p) (j : Fin q) :
    pivot xi zeta u a j * synthTwo xi zeta h a j =
      synthTwo xi zeta (fun k i => h k i-u*h (k-1) (i-1)) a j := by
  rw [synthTwo_sub, synthTwo_scale, synthTwo_shift hx hz]
  unfold pivot
  ring

/-- Applying both Fourier tables converts the base-pivot equation
into the diagonal-predecessor recurrence, in both directions. -/
theorem main_iff_recurrence [NeZero p] [NeZero q] {xi zeta : F}
    (hx : xi^p=1) (hz : zeta^q=1)
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (u : F) (h z : Fin p → Fin q → F) :
    (∀ a j, pivot xi zeta u a j*synthTwo xi zeta h a j = synthTwo xi zeta z a j) ↔
      ∀ k i, h k i = u*h (k-1) (i-1)+z k i := by
  simp only [synthTwo_pivot hx hz]
  constructor
  · intro hEq
    have hy := (synthTwo_bijective hxi hzeta).1 (funext fun a => funext fun j => hEq a j)
    intro k i
    have hy' := congrFun (congrFun hy k) i
    exact (sub_eq_iff_eq_add.mp hy').trans (add_comm _ _)
  · intro hy a j
    have hEq : (fun k i => h k i-u*h (k-1) (i-1)) = z := by
      funext k i
      rw [hy k i]
      ring
    rw [hEq]

/-- The extra directions' last contribution is subtraction of
w_k*z_k. The weight is independent of column position j; this
is why each row's b-Fourier transform preserves it as a scalar. -/
theorem last_iff_coefficients {zeta : F}
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (w : Fin p → F) (h z v : Fin p → Fin q → F) :
    (∀ k j, synth zeta (v k) j =
      synth zeta (h k) j - w k*synth zeta (z k) j) ↔
      ∀ k i, v k i = h k i-w k*z k i := by
  constructor
  · intro hh k i
    have hh' : synth zeta (v k) = synth zeta (fun i => h k i-w k*z k i) := by
      funext j
      rw [synth_sub,synth_scale]
      exact hh k j
    exact congrFun ((synth_bijective hzeta).1 hh') i
  · intro hh k j
    have hEq : v k = (fun i => h k i-w k*z k i) := funext (hh k)
    rw [hEq,synth_sub,synth_scale]

theorem source_support_iff {zeta : F}
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (I : Finset (Fin p)) (z : Fin p → Fin q → F) :
    (∀ k, k ∉ I → ∀ j, synth zeta (z k) j=0) ↔
      ∀ k, k ∉ I → ∀ i, z k i=0 := by
  constructor
  · intro h k hk i
    have he : synth zeta (z k) = synth zeta (fun _ => 0) := by
      funext j
      rw [h k hk j]
      simp [synth]
    exact congrFun ((synth_bijective hzeta).1 he) i
  · intro h k hk j
    rw [show z k = (fun _ => 0) from funext (h k hk)]
    simp [synth]

/-- Retaining just D permits the last coordinate data to be expressed
as exactly the radial Fourier frequencies in D. -/
theorem synth_mask (zeta : F) (D : Finset (Fin q)) (x : Fin q → F) (j : Fin q) :
    synth zeta (fun i => if i ∈ D then x i else 0) j =
      ∑ i∈D, charAt zeta i j*x i := by
  unfold synth
  simp [mul_ite]

theorem radial_support_iff {zeta : F}
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (D : Finset (Fin q)) (v : Fin p → Fin q → F) :
    (∃ x : Fin p → Fin q → F, ∀ k j,
      synth zeta (v k) j=∑ i∈D, charAt zeta i j*x k i) ↔
        ∀ k i, i ∉ D → v k i=0 := by
  constructor
  · rintro ⟨x,hx⟩ k i hi
    have he : synth zeta (v k) = synth zeta (fun i => if i ∈ D then x k i else 0) := by
      funext j
      rw [synth_mask]
      exact hx k j
    have hv := congrFun ((synth_bijective hzeta).1 he) i
    simpa [hi] using hv
  · intro h
    refine ⟨v, fun k j => ?_⟩
    have he : v k = (fun i => if i ∈ D then v k i else 0) := by
      funext i
      by_cases hi : i ∈ D
      · rw [if_pos hi]
      · rw [if_neg hi,h k i hi]
    exact (congrArg (fun y => synth zeta y j) he).trans (synth_mask zeta D (v k) j)

theorem chart_iff_cyclic [NeZero p] [NeZero q] {xi zeta : F}
    (hx : xi^p=1) (hz : zeta^q=1)
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (u : F) (w : Fin p → F) (I : Finset (Fin p)) (D : Finset (Fin q))
    (h z v : Fin p → Fin q → F) :
    ((∀ a j, pivot xi zeta u a j*synthTwo xi zeta h a j = synthTwo xi zeta z a j) ∧
      (∀ k j, synth zeta (v k) j =
        synth zeta (h k) j-w k*synth zeta (z k) j) ∧
      (∀ k, k ∉ I → ∀ j, synth zeta (z k) j=0) ∧
      (∃ x : Fin p → Fin q → F, ∀ k j,
        synth zeta (v k) j=∑ i∈D, charAt zeta i j*x k i)) ↔
    ((∀ k i, h k i=u*h (k-1) (i-1)+z k i) ∧
      (∀ k i, v k i=h k i-w k*z k i) ∧
      (∀ k, k ∉ I → ∀ i, z k i=0) ∧
      (∀ k i, i ∉ D → v k i=0)) := by
  rw [main_iff_recurrence hx hz hxi hzeta, last_iff_coefficients hzeta,
    source_support_iff hzeta, radial_support_iff hzeta]

#print axioms pivotMap_bijective
#print axioms chart_iff_cyclic
end RectangularH3.StationaryFourier129
