import ThirdG9QActualSliceZero1207
import ThirdG9OddPairedSideInput1328
import ThirdG9OddDiagonalActual1300
import ThirdG9OddOrdinaryCrossActual1300
import ThirdG9LiteralPairSide0945

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
noncomputable section

/-- The Q physical slice is killed by ordinary tests supplied by the
actual mask/labels. Only the two shared-bridge tests are given separately;
they come from the same augmented kernel, not from generic labels. -/
theorem g9_odd_actual_q_slice1328 {a b c r u : ℕ} {S B O E I J : Type*}
    [Fintype S] [DecidableEq B] [Fintype O] [Fintype E] [Fintype I] [Fintype J]
    (recv : Fin c → B) (b0 : B) (P Q : Fin c) (hne : P≠Q)
    (hP : recv P=b0) (hQ : recv Q=b0)
    (own : Fin r → Fin c) (star : Fin r → Option B) (target : Fin r → Finset (Fin c))
    (ht : ∀ i k, k∈target i → star i=some (recv k))
    (l k : S → Fin r) (rev : S → Bool) (i : Fin r)
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (tag : Fin u ⊕ (O ⊕ Fin 3) ↪ Fin r)
    (br : E → S) (L K : E → O) (d : E → Bool)
    (hOwn : ∀ j, own (tag (.inl j))=Q)
    (hL : ∀ e, l (br e)=tag (.inr (.inl (L e))))
    (hK : ∀ e, k (br e)=tag (.inr (.inl (K e))))
    (hRev : ∀ e, rev (br e)= !d e)
    (hT : ∀ e, target (l (br e))={Q})
    (raw : G9BridgeRaw0453 a b r → ℂ)
    (hGuard : eval raw (g9OwnerGuard0945 σ τ (fun j => tag (.inl j)))≠0)
    (hRank : Function.Surjective ((g9NormalizedFamily0945 L K d).map
      (eval (fun j => eval raw (g9ActualQBridgePull0857 σ τ tag j)))).mulVec)
    (w : G9PairRow0945 a b c P Q → ℂ) :
    let x (m : Fin r) (j : Fin a) := raw (.inl (.inl (m,j)))
    let y (m : Fin r) (j : Fin b) := raw (.inl (.inr (m,j)))
    let v := fun h => raw (.inr (.inl h))
    let z := fun h => raw (.inr (.inr h))
    let F := g9PairSliceEval0945 w Q (by simp)
    (g9PairAugment0857 {P,Q} (g9OddPairSelect1328 recv own star l b0)
      x y own (g9LiteralMaskedExtra0857 target) l k rev i P Q v z)ᵀ.mulVec w=0 →
    F (x (tag (.inr (.inr 0)))) z = 0 →
    F (x (tag (.inr (.inr 0)))) (y (tag (.inr (.inr 1)))) = 0 →
    ∀ j k, w ⟨(j,k,Q),by simp⟩=0 := by
  classical
  dsimp only
  intro hMat hVel hCross
  let x (m : Fin r) (j : Fin a) := raw (.inl (.inl (m,j)))
  let y (m : Fin r) (j : Fin b) := raw (.inl (.inr (m,j)))
  let v := fun h => raw (.inr (.inl h))
  let z := fun h => raw (.inr (.inr h))
  have hOwner (j : Fin u) :
      (∀ f, g9PairSliceEval0945 w Q (by simp) f (y (tag (.inl j)))=0) ∧
      (∀ g, g9PairSliceEval0945 w Q (by simp) (x (tag (.inl j))) g=0) := by
    have h0 : own (tag (.inl j))∈({P,Q} : Finset (Fin c)) := by simp [hOwn j]
    obtain ⟨hA,hB⟩ := g9_odd_pair_select_arms1328 (a:=a) (b:=b) recv own star l b0
      (tag (.inl j)) (by rw [hOwn j,hQ])
    have hh := g9_pair_owner_slice_zero0945 (g9OddPairSelect1328 recv own star l b0)
      x y own (g9LiteralMaskedExtra0857 target) l k rev i P Q hne v z w hMat
        (tag (.inl j)) h0 hA hB
    simpa only [hOwn j] using hh
  obtain ⟨hX,hY⟩ := g9_odd_pair_owner_dets1328 σ τ (fun j => tag (.inl j)) raw hGuard
  have hD := g9_odd_diagonal_actual1300 recv b0 P Q hne hP hQ own star x y
    (g9LiteralMaskedExtra0857 target) l k rev i v z w hMat
  have hE := g9_odd_ordinary_cross_actual1300 recv b0 P Q hne hP hQ own star target ht
    x y l k rev i v z w hMat
  apply g9_q_actual_slice_zero1207 σ τ tag raw L K d w (by simp)
    (fun j => (hOwner j).2) (fun j => (hOwner j).1) hX hY
    (fun e => (hD (tag (.inr (.inl e)))).2) _
    (hD (tag (.inr (.inr 0)))).2 (hD (tag (.inr (.inr 1)))).2 hVel hCross hRank
  intro e
  have hh := (hE (br e)).2 (hT e)
  rw [hRev e,hL e,hK e] at hh
  cases hd : d e <;> simpa [hd] using hh

end
end RectangularH3.ThirdG9
