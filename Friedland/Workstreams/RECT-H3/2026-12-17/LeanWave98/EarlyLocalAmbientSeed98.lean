import EarlyLocalAmbientReceiver98
import EarlySlotThirdWitness102

namespace RectangularH3.EarlyTransport46

open Matrix Packet Centered.AmbientCharge

noncomputable section
variable {a b c r m t : ℕ}

/-- Produces a full rank real ambient receiver witness by moving only
tagged exterior third vectors. The receiving chart formed from the
frozen own and incoming raw labels stays exactly the same. -/
theorem pure_receiver_ambient_seed98
    (g : Fin a) (y : ListOf r b) (z₀ : ListOf r c)
    (own : Fin m → Fin r) (head : Fin t → Fin r)
    (mid eval : Fin (c-t) × Fin (b-m) → Fin r)
    (consistent : ∀ i j, eval i = eval j → i.1 = j.1)
    (exterior : ∀ i j, head i ≠ eval j)
    (F : Matrix (Fin b) (Fin (b-m)) ℂ) (G : Matrix (Fin c) (Fin (c-t)) ℂ)
    (hF : QuotientSplit (labelRows y own) F)
    (hG : QuotientSplit (labelRows z₀ head) G)
    (hmid : ∀ h, Function.Surjective
      (fun u => vecMul u (labelRows y (fun j => mid (h,j)) * F))) :
    ∃ z : ListOf r c,
      (∀ i, z (head i) = z₀ (head i)) ∧
      Function.Surjective (block (pureReceiverKeys98 own head mid eval) y z).mulVec := by
  obtain ⟨L,hL⟩ := hG.lifted
  obtain ⟨Z,hkeep,hZ⟩ := frozen_actual_third_axes102 G L hL (Matrix.of z₀) eval consistent
  have hhead (i : Fin t) : Z (head i) = z₀ (head i) :=
    hkeep _ (fun ⟨j,hj⟩ => exterior i j hj.symm)
  have hG' : QuotientSplit (labelRows Z head) G := by
    have he : labelRows Z head = labelRows z₀ head := by
      ext i j
      exact congrFun (hhead i) j
    rw [he]
    exact hG
  refine ⟨Z,hhead,pure_receiver_ambient_rank98 g y Z own head mid eval F G hF hG' ?_ hmid⟩
  intro h j
  funext q
  change (Z*G) (eval (h,j)) q = (1 : Matrix (Fin (c-t)) (Fin (c-t)) ℂ) h q
  simpa only [Matrix.one_apply,eq_comm] using hZ (h,j) q

#print axioms pure_receiver_ambient_seed98
end
end RectangularH3.EarlyTransport46
