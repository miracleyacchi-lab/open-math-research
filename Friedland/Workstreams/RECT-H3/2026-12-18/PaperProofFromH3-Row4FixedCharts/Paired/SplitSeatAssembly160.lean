import SplitLiteralMatrix159
import PacketReceiver

namespace RectangularH3.SmallWide.Split160
open Matrix Submodule MvPolynomial RectangularH3.Packet
open RectangularH3.SmallWide.Split159
open Centered.AmbientCharge RectangularH3.Packet.Star
noncomputable section

variable {J : Type*} {k e : ℕ}

abbrev intoSeat (s : Fin e) : (Fin k → ℂ) →ₗ[ℂ] (Fin k × Fin e → ℂ) :=
  pairL (axis s)

/-- Seat-wise generation implies full rank of the literal tensor receiver.
This is a direct sum of coordinate seats, not a sum of overlapping images. -/
theorem span_of_fixed_seat_spans (Y : J → Fin k → ℂ) (slot : J → Fin e)
    (h : ∀ s : Fin e,
      span ℂ (Set.range (fun j : {j : J // slot j=s} => Y j.val))=⊤) :
    span ℂ (Set.range (fun j => pair (Y j) (axis (slot j))))=⊤ := by
  classical
  let S := span ℂ (Set.range (fun j => pair (Y j) (axis (slot j))))
  have hI (s : Fin e) (x : Fin k → ℂ) : intoSeat (k:=k) s x ∈ S := by
    have hle : span ℂ (Set.range (fun j : {j : J // slot j=s} => Y j.val)) ≤
        S.comap (intoSeat s) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change pair (Y j.val) (axis s) ∈ S
      have hj : pair (Y j.val) (axis (slot j.val)) ∈ S := subset_span ⟨j.val,rfl⟩
      simpa only [j.property] using hj
    rw [h s] at hle
    exact hle (mem_top : x ∈ (⊤ : Submodule ℂ (Fin k → ℂ)))
  apply top_unique
  intro x _
  have hx : (∑ s : Fin e, intoSeat s (fun i => x (i,s))) = x := by
    funext t
    simp [intoSeat,pairL,pair,axis,mul_ite]
  rw [← hx]
  exact Submodule.sum_mem S fun s _ => hI s _

theorem literal_rank_of_fixed_seat_spans {V : Type*} {b c : ℕ} [Fintype J]
    (p : V → ℂ)
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial V ℂ))
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → MvPolynomial V ℂ)
    (slot : J → Fin e)
    (hz : ∀ j, vecMul (fun i => eval p (Z j i)) (G.map (eval p))=axis (slot j))
    (hy : ∀ s : Fin e, span ℂ (Set.range (fun j : {j : J // slot j=s} =>
      vecMul (fun i => eval p (Y j.val i)) (F.map (eval p)))) = ⊤) :
    Function.Surjective ((literalReceiverMatrix F G Y Z).map (eval p)).mulVec := by
  apply surj_of_span_literal_receiver_eval
  simp_rw [hz]
  exact span_of_fixed_seat_spans _ slot hy

#print axioms span_of_fixed_seat_spans
#print axioms literal_rank_of_fixed_seat_spans
end
end RectangularH3.SmallWide.Split160
