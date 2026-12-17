import CenteredReceiving107

namespace RectangularH3.EarlyTransport46

open Matrix
open Packet
open Centered.AmbientCharge

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]

/-- Exact source of a supported receiving product. An ordinary label
uses its literal first arm. A charged row uses a joint original-plan
coefficient vector and its actual separated drift, not a dimension count. -/
theorem genuine_projected_packet_row97 {K E : Fin a → ℕ}
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (E g)) (Fin c) ℂ)
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (f : ListOf r a) (s d : Fin r → ℂ) (V : ListOf r a)
    (p : Plan J x f s)
    (g : Fin a) (v : Slots K E → ℂ)
    (source :
      (∃ i : Fin r, jointProj P Q (box (Pi.single g 1) (y i) (z i)) = v) ∨
      (∃ u ∈ charges x y z f s p, jointProj P Q (innerMap x y z f s V d p u) = v)) :
    v ∈ (packed x y z f s V d p).map (jointProj P Q) := by
  rcases source with ⟨i,hi⟩ | ⟨u,hu,he⟩
  · have hf : box (Pi.single g 1) (y i) (z i) ∈ front x y z f s p :=
      (le_sup_left : tangentRows x y z ≤ front x y z f s p) (first_mem x y z i _)
    exact Submodule.mem_map.mpr ⟨_,
      (le_sup_left : front x y z f s p ≤ packed x y z f s V d p) hf,hi⟩
  · have hh : innerMap x y z f s V d p u ∈
        (charges x y z f s p).map (innerMap x y z f s V d p) :=
      Submodule.mem_map.mpr ⟨u,hu,rfl⟩
    exact Submodule.mem_map.mpr ⟨_,
      (le_sup_right : (charges x y z f s p).map (innerMap x y z f s V d p) ≤
        packed x y z f s V d p) hh,he⟩

/-- FIRST_GAP/SECOND_GAP quotient assembly on one original configuration.
The full-pivot coefficients, own and incoming arms, supported pure
products, and genuine ordinary/charged origins all use the same x,y,z.
Only the explicit slot-matrix ranks are required here; this theorem
does not assert them generically from the integer packet budgets. -/
theorem grid_of_genuine_packed_slots97
    (x : ListOf r a) (y : ListOf r b) (z : ListOf r c)
    (f : ListOf r a) (s d : Fin r → ℂ) (V : ListOf r a)
    (p : Plan J x f s)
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
      (∃ u ∈ charges x y z f s p,
        jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ) (innerMap x y z f s V d p u) =
          receivingProduct g (Y g h j) (Z g h))) :
    GridSpan a b c r := by
  let π := jointProj (fun g => (F g)ᵀ) (fun g => (G g)ᵀ)
  let A := packed x y z f s V d p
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
  have hKer : LinearMap.ker π ≤ A :=
    (global_front_of_arms S y z m t own top hL hT F G hF hG).trans (le_sup_left : S ≤ A)
  have hMap : A.map π = ⊤ :=
    receiving_top_of_physical_slots (A.map π) Z n Y hz hy
      (fun g h j => genuine_projected_packet_row97 _ _ x y z f s d V p g _ (hRows g h j))
  have hAll : A = ⊤ := by
    apply top_unique
    intro w _
    have hw : π w ∈ A.map π := hMap.symm ▸ Submodule.mem_top
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hw
    have hk : w-u ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    exact (sub_add_cancel w u) ▸ A.add_mem (hKer hk) hu
  exact grid_of_packed x y z f s V p d hAll

#print axioms genuine_projected_packet_row97
#print axioms grid_of_genuine_packed_slots97

end
end RectangularH3.EarlyTransport46
