import CoreFanJointDominance328
import CoreFanJointUnShear330

/-! A coupled polynomial guard can be met by the actual graph and actual
scalar record of one physical reserve completion, after unshearing.
The input is the already constructed common chart of the given seed. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s h B T E : ℕ} {σ κ : Type}
variable [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

omit [Fintype G] [DecidableEq G] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem fan_joint_shear_readout331 (mark : Fin k ↪ Fin p)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ)
    (u : JointVars320 mark s h B σ → ℂ) (a : ReserveNonmark192 mark s) (d : Out149 q) :
    let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ :=
      fun d b => (W.map (eval (u ∘ Sum.inl))) d (i,w b)
    eval u (jointScalarPoly320 mark W w incl lam a d) =
      (∑ i, ((baseScalarRow197 F a).mulVecLin+lam • (F (incl i)).mulVecLin)
          (fun b => u (.inr ((a,i),b)))) d := by
  classical
  dsimp only
  let F (i : Fin p) : Matrix (Out149 q) (Fin B) ℂ := fun d b => (W.map (eval (u ∘ Sum.inl))) d (i,w b)
  simp only [Finset.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  change _ = ∑ i, ((baseScalarRow197 F a).mulVec (fun b => u (.inr ((a,i),b)))) d +
    ∑ i, lam * ((F (incl i)).mulVec (fun b => u (.inr ((a,i),b)))) d
  rcases a with a | x <;>
    simp [jointScalarPoly320,jointCoreCoeff320,eval_rename,baseScalarRow197,F,
      Matrix.mulVec,dotProduct,Finset.sum_add_distrib,Finset.mul_sum,add_mul,mul_assoc]

theorem fan_actual_completed_record_dominance331
    (D : Blocks149 n q R p) (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (X : Matrix (Label149 R) (Fin p) (MultiP290 σ))
    (Y : Matrix (Label149 R) (Col149 n) (MultiP290 σ))
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (hWB : W * multiRadial291 X Y = 0)
    (hL : ∀ i : Fin p, i.val < k → P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (vel : Module.Basis σ ℂ (coreVelocities154 D))
    (gE : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)) ≃ₗ[ℂ] (κ → ℂ))
    (read : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hRead : ∀ z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)),
      read (fanPackGraph321 z.val) = gE z)
    (honto : Function.Surjective (graphDifferential154 D (markedProject156 D P k)))
    (hDeriv : ∀ a i j d,
      HasDerivAt (fun t : ℂ => actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
        (((graphDifferential154 D (markedProject156 D P k)) (vel a)).val i j d) 0)
    (w : Fin B ≃ Col149 n) (l : Fin (p*B-E) ≃ Label149 R)
    (incl : Fin h ↪ Fin p) (mark : Fin k ↪ Fin p)
    (cap : T*h≤B) (ht : k≤T) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (hQ : Fintype.card (Out149 q)=E) (hE : E≤p*B)
    (hCore : Function.Surjective (Matrix.of (fun j (v : Fin h × Fin B) =>
      fanActualCore327 W w 0 (incl v.1) j v.2)).mulVec)
    (actual : (σ ⊕ JointPrivate325 mark s h B → ℂ) → Prop) (hActual : Generic actual)
    (hGood : ∀ u, actual u →
      Function.Surjective (((multiRadial291 X Y)ᵀ).map (eval (u ∘ Sum.inl))).mulVec ∧
      Function.Surjective (fanPrefixMatrix262 (W.map (eval (u ∘ Sum.inl))) incl).mulVec ∧
      ∀ j, (reserveFrame301 mark cap ht extra (fun q b => u (.inr (q.1,q.2,b))) j).det ≠ 0) :
    ∀ P₀ : MvPolynomial (κ ⊕ ScalarGuardIndex199 mark s (Out149 q)) ℂ, P₀ ≠ 0 →
      ∃ u, actual u ∧
      ∃ f : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Out149 q → ℂ),
        let M := W.map (eval (u ∘ Sum.inl))
        let x := X.map (eval (u ∘ Sum.inl))
        let y := Y.map (eval (u ∘ Sum.inl))
        let g := fanPackGraph321 (actualGraph156 D P k M)
        coreFanRealizes199 (core:=incl) mark
          (fun base g' => base.M = fanActualCore327 W w (u ∘ Sum.inl) ∧
            base.oldX = x ∘ l ∧ base.oldY = (fun t b => y (l t) (w b)) ∧ g' = g)
          (literalScalarValue199 (mark:=mark) f) g ∧
        eval (Sum.elim (read g) (literalScalarValue199 (mark:=mark) f)) P₀ ≠ 0 := by
  classical
  intro P₀ hP₀
  obtain ⟨lam,_,hHit⟩ := fan_actual_whole_record_dominance328 (s:=s) D P W h0 hL
    vel gE read hRead honto hDeriv w incl mark hCore 0 actual hActual
  obtain ⟨u,hu,hValue⟩ := hHit (bind₁ (fanJointScalarSubst330 extra (-1)) P₀)
    (fan_joint_unshear_nonzero330 extra P₀ hP₀)
  obtain ⟨hr,hp,hv⟩ := hGood u hu
  let v : (ReserveNonmark192 mark s × Fin h) × Fin B → ℂ :=
    fun q => u (.inr (q.1.1,q.1.2,q.2))
  obtain ⟨f,hf,hReal⟩ := fan_joint_evaluated_literal311 D P X Y W hWB w l incl mark cap ht
    extra hQ hE (u ∘ Sum.inl) hr hp lam v hv
  refine ⟨u,hu,f,hReal,?_⟩
  let g := read (fanPackGraph321 (actualGraph156 D P k (W.map (eval (u ∘ Sum.inl)))))
  have hReadout : fanSplitReadout324
      (fun x => read (fanPackGraph321 (actualGraph156 D P k (W.map (eval x)))))
      (fun x => fanScalarChart325 (s:=s) mark lam
        (fanActualCore327 W w x ∘ incl) (baseScalarRow197 (s:=s) (mark:=mark) (fanActualCore327 W w x))) u =
      Sum.elim g (fun i => f (scalarGuardCell198 mark extra i.1) i.2) := by
    funext i
    rcases i with i | ⟨a,d⟩
    · rfl
    · let u' : JointVars320 mark s h B σ → ℂ := Sum.elim (u ∘ Sum.inl) v
      change (fanScalarVelocity281 lam (fanActualCore327 W w (u ∘ Sum.inl) ∘ incl)
          (baseScalarRow197 (s:=s) (mark:=mark) (fanActualCore327 W w (u ∘ Sum.inl)))
          (fun a ib => u (.inr (a,ib.1,ib.2)))) a d = f (scalarGuardCell198 mark extra a) d
      have hEval := jointScalar_eval320 mark W w incl lam u' a d
      have hShear := fan_joint_shear_readout331 mark W w incl lam u' a d
      exact hEval.symm.trans (hShear.trans (congrFun (hf a) d).symm)
  rw [hReadout,fan_joint_unshear_eval330] at hValue
  exact hValue

#print axioms fan_actual_completed_record_dominance331
end
end RectangularH3.FortyEight.SmallWide
