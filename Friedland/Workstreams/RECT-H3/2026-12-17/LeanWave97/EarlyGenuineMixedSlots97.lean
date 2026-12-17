import CenteredReceiving107
import PacketMixedCore

namespace RectangularH3.EarlyTransport46

open Matrix Filter Topology
open Packet
open Centered.AmbientCharge

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- The literal full front persists through both the packet suppression and
the final power separation, with the *same* filled and plain velocities. -/
theorem genuine_front_mixed_core97
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s d : Fin r → ℂ) (order : Fin r → ℕ) (Vplain Vfill : ListOf r a)
    (hord : Function.Injective order) (p : Plan J x f s) :
    front x y z f s p ≤ mixedCore x y z f d order Vplain Vfill := by
  intro w hw
  refine ⟨fun _ => w,tendsto_const_nhds,?_⟩
  refine (usable_slopes order hord p.eval p.mid).mono fun ρ hρ => ?_
  let pr : Plan J x f (coreSlope order ρ) := ⟨p.eval,p.mid,p.owner,p.dest,hρ⟩
  exact mixed_front x f Vfill (coreVel order Vplain ρ) y z (coreSlope order ρ) d pr hw

/-- Same-configuration receiver assembly after all five actual
perturbation limits. Plain and filled rows must both be present in the
same mixedCore; membership in two independently chosen degenerations
does not suffice. Slot ranks and actual row provenance remain inputs. -/
theorem grid_of_genuine_mixed_slots97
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
    (Z : ∀ g, Matrix (Fin (c-t g)) (Fin (c-t g)) ℂ)
    (n : ∀ g, Fin (c-t g) → ℕ)
    (Y : ∀ g h, Matrix (Fin (n g h)) (Fin (b-m g)) ℂ)
    (hz : ∀ g, Function.Surjective (fun u => vecMul u (Z g)))
    (hy : ∀ g h, Function.Surjective (fun u => vecMul u (Y g h)))
    (hRows : ∀ g h j,
      (∃ i : Fin r,
        jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) (box (Pi.single g 1) (y i) (z i)) =
          receivingProduct g (Y g h j) (Z g h)) ∨
      (∃ row ∈ mixedCore x y z f d order Vplain Vfill,
        jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) row =
          receivingProduct g (Y g h j) (Z g h))) :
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
    apply receiving_top_of_physical_slots (A.map π) Z n Y hz hy
    intro g h j
    rcases hRows g h j with ⟨i,hi⟩ | ⟨row,hm,he⟩
    · exact Submodule.mem_map.mpr ⟨_,hFront ((le_sup_left : tangentRows x y z ≤ S) (first_mem x y z i _)),hi⟩
    · exact Submodule.mem_map.mpr ⟨_,hm,he⟩
  have hAll : A = ⊤ := by
    apply top_unique
    intro w _
    have hw : π w ∈ A.map π := hMap.symm ▸ Submodule.mem_top
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hw
    have hk : w-u ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    exact (sub_add_cancel w u) ▸ A.add_mem (hKer hk) hu
  exact grid_of_mixed_core x y z f d order Vplain Vfill hAll
#print axioms genuine_front_mixed_core97
#print axioms grid_of_genuine_mixed_slots97

end
end RectangularH3.EarlyTransport46
