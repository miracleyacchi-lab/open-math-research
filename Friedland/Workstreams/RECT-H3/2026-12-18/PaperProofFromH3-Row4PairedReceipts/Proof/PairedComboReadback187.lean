import PairedComboOrigin187
import SplitFrozenNestedVandermonde172

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split172
noncomputable section

variable {a b r u v o i : ℕ} {M W T : Fin a → ℕ}
variable {next : Equiv.Perm (Fin a)}

/-- The frozen combination is the actual masked donor vector whenever
its two owner embeddings and its successor chart agree with the genuine
physical ones. This identity holds at an arbitrary common raw evaluation,
not merely at a convenient local rank witness. -/
theorem fixed_core_nested_eval
    (R : (Σ i, Fin (M i)) ≃ Fin r) (q : TailBand b M next W T) {t : ℕ}
    (B : Labels r (M q.owner) (M (next q.owner)) t o i)
    (hd : B.donor=lab R q.owner) (hs : B.successor=lab R (next q.owner))
    (S : Fin (M (next q.owner)) ⊕ Fin (b-M (next q.owner)) ≃ Fin b)
    (E : FixedTailFrame q) (U : Fin u ↪ Fin (M q.owner)) (V : Fin v ↪ Fin q.d)
    (p : RawVar r b → ℂ)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : H=literalHeadQuotient S (labels (fun j k => p (j,k)) (lab R (next q.owner))))
    (j : Fin v) :
    (fun k => eval p (nestedRow B S E U V (W q.owner) (.inl (.inr j)) k)) =
      fixedCoreMid R q E (fun j k => p (j,k)) H (V j) := by
  let y : ListOf r b := fun j k => p (j,k)
  have h := eval_nestedRow B S E U V (W q.owner) y (.inl (.inr j))
  change (fun k => eval p (nestedRow B S E U V (W q.owner) (.inl (.inr j)) k)) =
    vecMul (coreMask (W q.owner) (donorFrame E
      (labels y B.donor * literalHeadQuotient S (labels y B.successor)) (V j)))
      (labels y B.donor) at h
  rw [h,hd,hs]
  change H=literalHeadQuotient S (labels y (lab R (next q.owner))) at hH
  rw [← hH]; rfl

/-- Read the genuine masked vector through the actual receiver quotient
in the *exact* frozen receipt column position (given by J.symm). -/
theorem fixed_core_frozen_receipt_column
    (R : (Σ i, Fin (M i)) ≃ Fin r) (q : TailBand b M next W T) (recv : Fin a)
    (B : Labels r (M q.owner) (M (next q.owner)) (M recv) o i)
    (hd : B.donor=lab R q.owner) (hs : B.successor=lab R (next q.owner))
    (hr : B.receiver=lab R recv)
    (S : Fin (M (next q.owner)) ⊕ Fin (b-M (next q.owner)) ≃ Fin b)
    (D : Fin (M recv) ⊕ Fin (b-M recv) ≃ Fin b)
    (E : FixedTailFrame q) (U : Fin u ↪ Fin (M q.owner)) (V : Fin v ↪ Fin q.d)
    (J : Index u v o i ≃ Fin (b-M recv)) (p : RawVar r b → ℂ)
    (H : Matrix (Fin b) (Fin (b-M (next q.owner))) ℂ)
    (hH : H=literalHeadQuotient S (labels (fun j k => p (j,k)) (lab R (next q.owner))))
    (j : Fin v) (l : Fin (b-M recv)) (hl : J.symm l=.inl (.inr j)) :
    vecMul (fixedCoreMid R q E (fun j k => p (j,k)) H (V j))
      (literalHeadQuotient D (labels (fun j k => p (j,k)) (lab R recv))) =
      ((frozenNestedMatrix B S D E U V (W q.owner) J).map (eval p)).col l := by
  have hc := frozen_nested_column B S D E U V (W q.owner) J p l
  dsimp only at hc
  rw [hl,hr] at hc
  rw [fixed_core_nested_eval R q B hd hs S E U V p H hH j] at hc
  exact hc

#print axioms fixed_core_nested_eval
#print axioms fixed_core_frozen_receipt_column
end
end RectangularH3.SmallWide.Paired186
