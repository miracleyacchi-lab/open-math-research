import EarlyGenuineMixedSlots97

namespace RectangularH3.EarlyTransport46

open Matrix Filter Topology
open Packet
open Centered.AmbientCharge

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- On the common raw configuration it suffices that the actual supported
projected vectors span each receiver block. Literal special slot coordinates
are not required at that common point, only used to construct local minors. -/
theorem receiver_top_of_actual_rank97 {K E : Fin a → ℕ} {T : Type*} [Fintype T]
    (S : Submodule ℂ (Slots K E → ℂ)) (g : Fin a)
    (row : T → Slots K E → ℂ)
    (hrow : ∀ u, row u ∈ S ⊓ blockSupported g)
    (hrank : Function.Surjective
      (fun v : T → ℂ => vecMul v (Matrix.of (fun u (q : Receiver (K:=K) (E:=E) g) => row u ⟨g,q⟩)))) :
    (S ⊓ blockSupported g).map (restrictReceiver g) = ⊤ := by
  classical
  choose coeff h using (fun p : Receiver (K:=K) (E:=E) g =>
    hrank (fun q => if p=q then (1:ℂ) else 0))
  refine receiver_top_of_basis_certificate S g row hrow coeff ?_
  intro p q
  simpa only [Matrix.vecMul_apply_eq_sum,Matrix.of_apply] using congrFun (h p) q

/-- Exact mixed-stage ambient lift from a same-configuration family of
supported, jointly spanning residual minors, independent of any coordinate
normal form used to prove individual nonempty witnesses. -/
theorem grid_of_genuine_mixed_rank97
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (f : ListOf r a) (s d : Fin r → ℂ) (order : Fin r → ℕ) (Vplain Vfill : ListOf r a)
    (hord : Function.Injective order) (p : Plan J x f s)
    (m t : Fin a → ℕ)
    (own : ∀ g, Fin (m g) → Fin r) (top : ∀ g, Fin (t g) → Fin r)
    (hown : ∀ g i, x (own g i) = Pi.single g 1)
    (F : ∀ g, Matrix (Fin b) (Fin (b-m g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-t g)) ℂ)
    (hF : ∀ g, QuotientSplit (labelRows y (own g)) (F g))
    (hG : ∀ g, QuotientSplit (labelRows z (top g)) (G g))
    (hTop : ∀ g i, x (top g i) = Pi.single g 1 ∨
      ∃ (n : ℕ) (don : Fin n → J), (∀ j, p.eval (don j) = top g i) ∧
        f (top g i) = Pi.single g 1 ∧ Function.Surjective
          (fun B : Fin n → ℂ => vecMul B (labelRows y (fun j => p.mid (don j)) * F g)))
    (T : Fin a → Type*) [∀ g, Fintype (T g)]
    (row : ∀ g, T g → Ambient a b c)
    (hRows : ∀ g j, row g j ∈ mixedCore x y z f d order Vplain Vfill)
    (hSupport : ∀ g j,
      jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) (row g j) ∈ blockSupported g)
    (hRank : ∀ g, Function.Surjective (fun v : T g → ℂ => vecMul v
      (Matrix.of (fun j (q : Fin (b-m g) × Fin (c-t g)) =>
        jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) (row g j) ⟨g,q⟩)))) :
    GridSpan a b c r := by
  let π := jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ)
  let A := mixedCore x y z f d order Vplain Vfill
  let S := front x y z f s p
  have hL : ∀ g i w, box (Pi.single g 1) (y (own g i)) w ∈ S := by
    intro g i w
    rw [← hown g i]
    exact (le_sup_left : tangentRows x y z ≤ S) (last_mem x y z (own g i) w)
  have hT : ∀ g i v, box (Pi.single g 1) v (z (top g i)) ∈ S := by
    intro g i v
    rcases hTop g i with h | ⟨j,don,he,hk,ho⟩
    · rw [← h]
      exact (le_sup_left : tangentRows x y z ≤ S) (middle_mem x y z (top g i) v)
    · exact incoming_arm_of_onto x y z f s p g (top g i) (own g) (hown g) don he hk (F g) (hF g) ho v
  have hFront : S ≤ A := genuine_front_mixed_core97 x y z f s d order Vplain Vfill hord p
  have hKer : LinearMap.ker π ≤ A :=
    (global_front_of_arms S y z m t own top hL hT F G hF hG).trans hFront
  have hMap : A.map π = ⊤ := by
    apply top_of_supported_receiver_maps
    intro g
    exact receiver_top_of_actual_rank97 (A.map π) g (fun j => π (row g j))
      (fun j => ⟨Submodule.mem_map.mpr ⟨_,hRows g j,rfl⟩,hSupport g j⟩) (hRank g)
  have hAll : A = ⊤ := by
    apply top_unique
    intro w _
    have hw : π w ∈ A.map π := hMap.symm ▸ Submodule.mem_top
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hw
    have hk : w-u ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    exact (sub_add_cancel w u) ▸ A.add_mem (hKer hk) hu
  exact grid_of_mixed_core x y z f d order Vplain Vfill hAll
#print axioms receiver_top_of_actual_rank97
#print axioms grid_of_genuine_mixed_rank97

end
end RectangularH3.EarlyTransport46
