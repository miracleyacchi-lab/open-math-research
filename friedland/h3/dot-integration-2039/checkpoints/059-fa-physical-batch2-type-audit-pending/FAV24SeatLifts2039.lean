import FAV24InitialReceiver2039
import PacketReceiver

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section

/-- Literal one physical Z matrix: fixed own+predecessor rows are
retained, each reserved or filler physical mark (an actual subset, not
necessarily all exterior points) gets the exact prescribed seat. -/
theorem actual_seat_lifts2039 {r c h ell : ℕ} {I : Type*}
    (fixed : Fin h↪Fin r) (placed : I↪Fin r)
    (disj : ∀i j,placed i≠fixed j)
    (base : Matrix (Fin h) (Fin c) ℂ)
    (Q : Matrix (Fin c) (Fin ell) ℂ)
    (split : ∃L : Matrix (Fin ell) (Fin c) ℂ,L*Q=1) (seat : I→Fin ell) :
    ∃ Z : Fin r→Fin c→ℂ,
      (∀j,Z (fixed j)=base j) ∧
      (∀i,Matrix.vecMul (Z (placed i)) Q=(1:Matrix (Fin ell) (Fin ell) ℂ) (seat i)) := by
  classical
  obtain ⟨L,hL⟩ := split
  let Z₀ : Fin r→Fin c→ℂ := Function.extend fixed base (fun _=>0)
  let Z : Fin r→Fin c→ℂ := Function.extend placed (fun i=>L (seat i)) Z₀
  refine ⟨Z,?_,?_⟩
  · intro j
    have notPlaced : fixed j∉Set.range placed := by
      intro h
      obtain ⟨i,eq⟩ := h
      exact disj i j eq
    change Function.extend placed (fun i=>L (seat i)) Z₀ (fixed j)=_
    rw [Function.extend_apply' _ _ _ notPlaced]
    exact fixed.injective.extend_apply _ _ _
  · intro i
    change Matrix.vecMul (Function.extend placed (fun i=>L (seat i)) Z₀ (placed i)) Q=_
    rw [placed.injective.extend_apply]
    exact congrFun hL (seat i)

/-- Start with an actual independent fixed Z block, take its true
quotient, and lift only the physically needed outside labels. -/
theorem actual_seat_quotient2039 {r c h : ℕ} {I : Type*}
    (bound : h≤c) (fixed : Fin h↪Fin r) (placed : I↪Fin r)
    (disj : ∀i j,placed i≠fixed j) (seat : I→Fin (c-h)) :
    ∃ Q : Matrix (Fin c) (Fin (c-h)) ℂ,∃ Z : Fin r→Fin c→ℂ,
      Function.Surjective (Matrix.mulVec (fun i=>Z (fixed i))) ∧
      Packet.QuotientSplit (fun i=>Z (fixed i)) Q ∧
      (∀i,Matrix.vecMul (Z (placed i)) Q=(1:Matrix (Fin (c-h)) (Fin (c-h)) ℂ) (seat i)) := by
  let U := standardRows2039 h c bound
  have hu := standardRows_surj2039 h c bound
  obtain ⟨Q,hQ⟩ := Packet.quotient_split U hu
  obtain ⟨Z,hZ,hSeat⟩ := actual_seat_lifts2039 fixed placed disj U Q hQ.lifted seat
  have eq : (fun i=>Z (fixed i) : Matrix (Fin h) (Fin c) ℂ)=U := funext hZ
  refine ⟨Q,Z,?_,?_,hSeat⟩
  · rw [eq]
    exact hu
  · rw [eq]
    exact hQ

#print axioms actual_seat_lifts2039
#print axioms actual_seat_quotient2039
end
end RectangularH3.FA2039S
