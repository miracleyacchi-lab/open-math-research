import FourDirect
import DirectPacking
import DirectAxes
import BoundaryPlateau
import BinarySmall

/-! Entire even second-normal layer, including the near-diagonal axes
for which the simpler split-pencil witness does not suffice. -/
namespace RectangularH3.Four
open Nodal Model Packing
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}

theorem card_nonrep (M : Model B n) :
    Fintype.card M.NonRep = Fintype.card B - 4 := by
  classical
  have h : Function.Injective M.rep := fun s t he => by simpa [M.hrep] using congrArg M.grp he
  let e : M.NonRep ≃ ↥((Set.range M.rep)ᶜ) :=
    Equiv.subtypeEquivRight (fun j => by
      change j ≠ M.rep (M.grp j) ↔ j ∉ Set.range M.rep
      constructor
      · rintro hj ⟨k,rfl⟩
        exact hj (congrArg M.rep (M.hrep k).symm)
      · intro hj he
        exact hj ⟨M.grp j,he.symm⟩)
  have hc : Fintype.card (Set.range M.rep) = 4 := by
    rw [Fintype.card_congr (Equiv.ofInjective M.rep h).symm,Fintype.card_fin]
  rw [Fintype.card_congr e,Fintype.card_compl_set,hc]

theorem card_off (g : B) : Fintype.card (Off g) = Fintype.card B - 1 := by
  classical
  let e : Off g ≃ ↥({g}ᶜ : Set B) :=
    Equiv.subtypeEquivRight (fun j => by simp)
  rw [Fintype.card_congr e,Fintype.card_compl_set,Set.card_singleton]

theorem card_labels (M : Model B n) : Fintype.card M.Labels =
    Fintype.card B + (Fintype.card B - 1) + (Fintype.card B - 4) + 1 +
      n*(Fintype.card B-1) := by
  simp only [Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_off,
    card_nonrep,Fintype.card_unit]
  omega

variable {a b c m : ℕ}

theorem even_large_span (h : Strict a b c) (hE : deficit a b c = L a b+2)
    (ham : a+b = 2*m) (hm : 6 ≤ m) : SpanAt a b c := by
  let t := (m-2)/2
  let u := (m-2)-t
  let n := a-4
  let r := expected a b c
  have hn' : a = n+4 := by dsimp [n]; have := h.first; omega
  have htm : t+u+2 = m := by dsimp [t,u]; omega
  have hA := h.first
  have hB := h.ordered₁
  let D := sizes t u b (by dsimp [t]; omega) (by dsimp [t,u]; omega)
    (by dsimp [t,u]; omega) (by omega) (by omega)
  have hn : n = 2*(t+u+2)-(b+4) := by dsimp [n]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hu : 0 < u := by dsimp [t,u]; omega
  obtain ⟨M,hM⟩ := D.actual_exists ht hu hn
  have hL : L a b = 2*(m-1) := by unfold L; omega
  have hE' : deficit a b c = 2*m := by omega
  have hsum : a*b = r+(2*m) := by
    unfold deficit at hE'
    change _ - r = _ at hE'
    omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hp : a*b*c ≤ (L a b+c)*r := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by omega)).mp
    rw [← hden]
    exact le_rfl
  have hc₀ : 2*(c*m) ≤ 2*(r*(m-1)) := by
    rw [hsum,hL,Nat.add_mul r (2*m) c,Nat.add_mul (2*(m-1)) c r,Nat.mul_comm c r] at hp
    have hh : (2*m)*c ≤ (2*(m-1))*r := by omega
    simpa only [Nat.mul_assoc,Nat.mul_comm m c,Nat.mul_comm (m-1) r] using hh
  have hc₁ : c*m ≤ r*(m-1) := Nat.le_of_mul_le_mul_left hc₀ (by decide)
  have hcm : c*(m-1)+c ≤ r*(m-1) := by
    conv_lhs at hc₁ => rw [show m=(m-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    exact hc₁
  have hc : c ≤ r := by
    by_contra! hn
    have ht := Nat.mul_le_mul_right (m-1) hn.le
    omega
  have hcost : c ≤ (r-c)*(m-1) := by rw [Nat.sub_mul]; omega
  have hcard : Fintype.card M.Labels = r := by
    rw [card_labels,D.cardCols]
    have hb4 : 4 ≤ b := hA.trans hB
    have hb_eq : b=(b-4)+4 := by omega
    have hEq : (n+4)*((b-4)+4) =
        ((b-4)+4 + ((b-4)+3) + (b-4) + 1 + n*((b-4)+3)) + ((n+4)+((b-4)+4)) := by ring
    have hEq' : a*b =
        (b+(b-1)+(b-4)+1+n*(b-1))+(a+b) := by
      rwa [← hn',← hb_eq,show (b-4)+3=b-1 by omega] at hEq
    omega
  let eR : Fin r ≃ M.Labels := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let eA : Fin a ≃ Ax n := Fintype.equivOfCardEq (by
    simp [Ax,Nat.add_comm 4 n,hn'])
  let eB : Fin b ≃ D.Cols := Fintype.equivOfCardEq (by simp [D.cardCols])
  change ComplexSpan a b c r
  apply span_of_direct (d := r-c) (w := m-1) (Nat.add_sub_of_le hc) hcost
  intro T _ hh s
  let s' : Stamps t u ↪ M.Labels :=
    ⟨fun p => Sum.inl (D.selected p), fun _ _ h => D.selected.injective (Sum.inl.inj h)⟩
  have hts : Fintype.card T ≤ Fintype.card (Stamps t u) := by
    rw [cardStamps,htm]
    omega
  exact direct_transport (s := s') (direct_relabel eA eB hM) eR s hts

theorem even_grid (h : Strict a b c) (hE : deficit a b c = L a b+2) (he : Even (a+b)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨m,hm⟩ := he
  by_cases hh : 6 ≤ m
  · exact grid_of_complex (even_large_span h hE (by omega) hh)
  · exact grid_through_six a b c h (by have := h.first; omega)

#print axioms even_grid
end
end RectangularH3.Four
