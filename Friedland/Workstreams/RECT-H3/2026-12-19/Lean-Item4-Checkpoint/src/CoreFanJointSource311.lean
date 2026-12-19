import CoreFanReserveLiteral310
import CoreFanWitnessFromMatrix200
import CoreFanReindex262
import CoreFanReserveOpen305

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s T h B E : ℕ} {σ : Type}

theorem fan_joint_evaluated_literal311
    (D : Blocks149 n q R p) (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
    (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (hWB : W * multiRadial291 X Y = 0)
    (w : Fin B ≃ Col149 n) (l : Fin (p*B-E) ≃ Label149 R)
    (incl : Fin h ↪ Fin p) (mark : Fin k ↪ Fin p)
    (cap : T*h≤B) (ht : k≤T) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (hQ : Fintype.card (Out149 q)=E) (hE : E≤p*B)
    (z : σ → ℂ)
    (hrad : Function.Surjective (((multiRadial291 X Y)ᵀ).map (eval z)).mulVec)
    (hpref : Function.Surjective (fanPrefixMatrix262 (W.map (eval z)) incl).mulVec)
    (lam : ℂ) (v : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
    (hv : ∀ j, (reserveFrame301 mark cap ht extra (fun q b => v (q,b)) j).det ≠ 0) :
    let M := W.map (eval z)
    let x := X.map (eval z)
    let y := Y.map (eval z)
    let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ := fun d b => M d (i,w b)
    let Gv := fun t : Fin p × Col149 n × Out149 q => actualGraph156 D P k M t.1 t.2.1 t.2.2
    ∃ L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Out149 q → ℂ),
      (∀ a, L (scalarGuardCell198 mark extra a) =
        ∑ i, ((baseScalarRow197 F a).mulVecLin+lam • (F (incl i)).mulVecLin)
          (fun b => v ((a,i),b))) ∧
      coreFanRealizes199 (core:=incl) mark
        (fun base g => base.M = F ∧ base.oldX = x ∘ l ∧
          base.oldY = (fun t b => y (l t) (w b)) ∧ g = Gv)
        (literalScalarValue199 (mark:=mark) L) Gv := by
  classical
  dsimp only
  let M := W.map (eval z)
  let x := X.map (eval z)
  let y := Y.map (eval z)
  have hB : (multiRadial291 X Y).map (eval z) = fanSource262 x y := by
    ext ij t
    exact map_mul (eval z) _ _
  have hA : M * fanSource262 x y = 0 := by
    rw [←hB,←Matrix.map_mul,hWB,Matrix.map_zero]
    exact map_zero _
  have hR : Function.Surjective (fanSource262 x y)ᵀ.mulVec := by
    rw [←hB,←Matrix.transpose_map]
    exact hrad
  obtain ⟨hAnn,hRad,hSel⟩ := fan_reindex_certificate262 M x y w l incl hA hR hpref
  let A := M.submatrix id (Equiv.prodCongr (Equiv.refl (Fin p)) w)
  let base := coreFanBaseWitness_of_matrix200 incl A (x ∘ l) (fun t b => y (l t) (w b))
    hAnn hRad hSel
  obtain ⟨S,L,J,hJ,vx,vy,_,hL,hMark,hInd,hKer⟩ := reserve_literal_explicit310 mark ht cap extra
    base.M incl base.selectedOnto lam v hv base.oldX base.oldY base.independent
    base.annihilated (Fintype.card_fin _) hQ hE
  exact ⟨L,hL,base,⟨rfl,rfl,rfl,rfl⟩,S,L,J,hJ,vx,vy,rfl,hMark,hInd,hKer⟩

open RectangularH3.Contact

theorem generic_reindex311 {α β : Type} (f : α ↪ β) {A : (α → ℂ) → Prop}
    (hA : Generic A) : Generic (fun z : β → ℂ => A (z ∘ f)) := by
  obtain ⟨P,hP,h⟩ := hA
  refine ⟨rename f P,fun he => hP ((rename_injective f f.injective) (by simpa using he)),?_⟩
  intro z hz
  exact h _ (by rwa [eval_rename] at hz)

theorem fan_joint_common_opens311 [Fintype σ] [DecidableEq σ]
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
  exact ⟨X,Y,W,hWB,
    (generic_reindex311 Function.Embedding.inl hOpen).and
      ((generic_reindex311 Function.Embedding.inl hRank).and
        (generic_reindex311 Function.Embedding.inr (fan_reserve_all_open305 mark cap ht extra))),
    hDeriv⟩

#print axioms fan_joint_common_opens311
#print axioms fan_joint_evaluated_literal311
end
end RectangularH3.FortyEight.SmallWide
