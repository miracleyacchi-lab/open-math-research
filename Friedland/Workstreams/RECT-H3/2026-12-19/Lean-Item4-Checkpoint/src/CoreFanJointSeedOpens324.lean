import CoreFanJointSource311

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s T h B E : ℕ} {σ : Type}

open RectangularH3.Contact

theorem fan_joint_common_opens_seed324 [Fintype σ] [DecidableEq σ]
    (D : Blocks149 n q R p) (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (hL : ∀ i : Fin p, i.val < k →
      P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D)) (vel : σ → coreVelocities154 D)
    (incl : Fin h ↪ Fin p)
    (hPref0 : Function.Surjective (fanPrefixMatrix262 (flatCore156 (seedCore156 D)) incl).mulVec)
    (mark : Fin k ↪ Fin p) (cap : T*h≤B) (ht : k≤T)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k)) :
    ∃ (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
      (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
      (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ)),
      multiZero290 W = flatCore156 (seedCore156 D) ∧
      W * multiRadial291 X Y = 0 ∧
      Generic (fun u : σ ⊕ (Slot301 mark (s:=s) (h:=h) × Fin B) → ℂ =>
        let z := u ∘ Sum.inl
        let v := u ∘ Sum.inr
        (Function.Surjective (W.map (eval z)).mulVec ∧
          Function.Surjective ((multiRadial291 X Y)ᵀ.map (eval z)).mulVec ∧
          ∀ i : Fin p, i.val < k → (P i * markedMatrix156 (W.map (eval z)) i).det ≠ 0) ∧
        Function.Surjective (fanPrefixMatrix262 (W.map (eval z)) incl).mulVec ∧
        ∀ j, (reserveFrame301 mark cap ht extra (fun q b => v (q,b)) j).det ≠ 0) ∧
      ∀ a i j d,
        HasDerivAt (fun t : ℂ =>
          actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
          (((graphDifferential154 D (markedProject156 D P k)) (vel a)).val i j d) 0 := by
  classical
  obtain ⟨X,Y,W,h0,hWB,hOpen,hDeriv⟩ := fan_core_marked_multichart293 D P hL hRad hKer hSurj vel
  let A := W.submatrix id (fun j : Fin h × Col149 n => (incl j.1,j.2))
  have hPrefix (z : σ → ℂ) : A.map (eval z) = fanPrefixMatrix262 (W.map (eval z)) incl := rfl
  have hRank : Generic (fun z : σ → ℂ =>
      Function.Surjective (fanPrefixMatrix262 (W.map (eval z)) incl).mulVec) := by
    have hs : Function.Surjective (A.map (eval 0)).mulVec := by
      rw [hPrefix,show W.map (eval 0) = _ from h0]
      exact hPref0
    exact (generic_surjective A ⟨0,hs⟩).mono (fun z hz => by rwa [← hPrefix])
  exact ⟨X,Y,W,h0,hWB,
    (generic_reindex311 Function.Embedding.inl hOpen).and
      ((generic_reindex311 Function.Embedding.inl hRank).and
        (generic_reindex311 Function.Embedding.inr (fan_reserve_all_open305 mark cap ht extra))),
    hDeriv⟩

#print axioms fan_joint_common_opens_seed324
end
end RectangularH3.FortyEight.SmallWide
