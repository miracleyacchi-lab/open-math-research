import OneForbiddenTransport
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators
namespace Friedland.RectH3.FirstGap

/-- Copy labels for packets; one label represents one whole packet of size two. -/
abbrev PacketCopies {ι : Type*} (m : ι → ℕ) := Σ i, Fin (m i)

private def rowCopiesEquiv {ι : Type*} (m : ι → ℕ) (i : ι) :
    {x : PacketCopies m // x.1 = i} ≃ Fin (m i) where
  toFun x := x.property ▸ x.val.2
  invFun j := ⟨⟨i,j⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j,k⟩,h⟩
    cases h
    rfl
  right_inv := fun _ => rfl

/-- Exact integral assignment of pair packet copies, avoiding one prescribed
sender/receiver pair.  The parity stage must already have used triple packets
and checked the remaining half-margin condition. -/
theorem assign_pair_packets {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (s : ι → ℕ) (d : κ → ℕ) (i : ι) (j : κ)
    (heq : ∑ r, s r = ∑ c, d c)
    (hfit : s i + d j ≤ ∑ r, s r) :
    ∃ f : PacketCopies s ≃ PacketCopies d,
      ∀ x : PacketCopies s, x.1 = i → (f x).1 ≠ j := by
  classical
  let A : Set (PacketCopies s) := { x | x.1 = i }
  let B : Set (PacketCopies d) := { x | x.1 = j }
  have hs : Fintype.card (PacketCopies s) = ∑ r, s r := by simp
  have hd : Fintype.card (PacketCopies d) = ∑ c, d c := by simp
  have hA : Fintype.card A = s i := by
    let e : A ≃ Fin (s i) := rowCopiesEquiv s i
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hB : Fintype.card B = d j := by
    let e : B ≃ Fin (d j) := rowCopiesEquiv d j
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  obtain ⟨f,hf⟩ := RectangularH3.Transportation.one_forbidden_bijection A B
    (hs.trans (heq.trans hd.symm)) (by rw [hA,hB,hs]; exact hfit)
  exact ⟨f, fun x hx => hf x hx⟩

#print axioms assign_pair_packets
end Friedland.RectH3.FirstGap
