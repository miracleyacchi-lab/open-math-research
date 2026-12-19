import CoreFanLowTransverse287
import CoreFanContactRelabel292

/-! Detect nonzero coefficients in a polynomial kernel without requiring
an independent choice of kernel vectors or ranks for different labels. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact

def fanOutsideActive371 {σ I J : Type*} [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) (i : J) (x : σ → ℂ) : Prop :=
  ∃ u : J → ℂ, (A.map (eval x)) *ᵥ u = 0 ∧ u i ≠ 0

theorem fan_outside_active_const371 {σ I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) (i : J) :
    ∃ B : Prop, Generic (fun x => fanOutsideActive371 A i x ↔ B) := by
  classical
  obtain ⟨d,U,hU⟩ := fan_kernel_frame287 A
  by_cases h : ∃ t, U i t ≠ 0
  · obtain ⟨t,ht⟩ := h
    refine ⟨True, (hU.and ⟨U i t,ht,fun _ hx => hx⟩).mono ?_⟩
    intro x hx
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    let u := (U.map (eval x)).col t
    have hu : u ∈ range (U.map (eval x)).mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨t,rfl⟩
    exact ⟨u,LinearMap.mem_ker.mp (hx.1 ▸ hu),hx.2⟩
  · have h0 (t : Fin d) : U i t = 0 := by
      by_contra hn
      exact h ⟨t,hn⟩
    refine ⟨False,hU.mono ?_⟩
    intro x hx
    refine ⟨?_,False.elim⟩
    rintro ⟨u,hu,hnu⟩
    have hu' : u ∈ ker (A.map (eval x)).mulVecLin := LinearMap.mem_ker.mpr hu
    rw [← hx] at hu'
    obtain ⟨v,hv⟩ := hu'
    apply hnu
    rw [← hv]
    simp [Matrix.mulVec,dotProduct,h0]

theorem fan_outside_active_transport_open371
    {σ I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    (A : Matrix I J (MvPolynomial σ ℂ)) (j : T → J)
    (P : (σ → ℂ) → Prop) (hP : Generic P)
    (hPerm : ∀ s t : T, ∃ π : Equiv.Perm σ, ∀ x, P x →
      fanOutsideActive371 A (j s) (x ∘ π) → fanOutsideActive371 A (j t) x) :
    Generic (fun x => P x ∧ ∀ s t, fanOutsideActive371 A (j s) x →
      fanOutsideActive371 A (j t) x) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  choose B hB using fun i => fan_outside_active_const371 A (j i)
  have hBC (s t : T) (hs : B s) : B t := by
    obtain ⟨π,hπ⟩ := hPerm s t
    obtain ⟨x,hx⟩ := ((hP.and (hB t)).and
      (fan_contact_generic_relabel292 (hB s) π)).nonempty
    exact hx.1.2.mp (hπ x hx.1.1 (hx.2.mpr hs))
  exact (hP.and (generic_forall hB)).mono fun x hx =>
    ⟨hx.1,fun s t hs => (hx.2 t).mpr (hBC s t ((hx.2 s).mp hs))⟩

#print axioms fan_outside_active_const371
#print axioms fan_outside_active_transport_open371
end RectangularH3.FortyEight.SmallWide
