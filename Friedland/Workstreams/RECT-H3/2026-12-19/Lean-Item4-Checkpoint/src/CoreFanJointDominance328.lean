import CoreFanAmbientRankInput327
import CoreFanRecordAligned304

/-! The record dominance conclusion for the literal shared chart:
both the graph and the reserve coordinates are included in the target
polynomial, not checked as two independent configurations. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s h B : ℕ} {σ κ : Type}
variable [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem fan_actual_whole_record_dominance328
    (D : Blocks149 n q R p) (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (hL : ∀ i : Fin p, i.val < k → P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (vel : Module.Basis σ ℂ (coreVelocities154 D))
    (E : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)) ≃ₗ[ℂ] (κ → ℂ))
    (read : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hRead : ∀ z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)),
      read (fanPackGraph321 z.val) = E z)
    (honto : Function.Surjective (graphDifferential154 D (markedProject156 D P k)))
    (hDeriv : ∀ a i j d,
      HasDerivAt (fun t : ℂ =>
        actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
        (((graphDifferential154 D (markedProject156 D P k)) (vel a)).val i j d) 0)
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (mark : Fin k ↪ Fin p)
    (hCore : Function.Surjective (Matrix.of (fun j (v : Fin h × Fin B) =>
      fanActualCore327 W w 0 (incl v.1) j v.2)).mulVec)
    (v₀ : JointPrivate325 mark s h B → ℂ)
    (actual : (σ ⊕ JointPrivate325 mark s h B → ℂ) → Prop) (hActual : Generic actual) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      ∀ Q : MvPolynomial (κ ⊕ (ReserveNonmark192 mark s × Out149 q)) ℂ, Q ≠ 0 →
        ∃ u, actual u ∧ eval
          (fanSplitReadout324
            (fun x => read (fanPackGraph321 (actualGraph156 D P k (W.map (eval x)))))
            (fun x => fanScalarChart325 (s:=s) mark lam
              (fanActualCore327 W w x ∘ incl) (baseScalarRow197 (s:=s) (mark:=mark) (fanActualCore327 W w x))) u) Q ≠ 0 := by
  classical
  let F (x : σ → ℂ) : Fin h → Matrix (Out149 q) (Fin B) ℂ :=
    fanActualCore327 W w x ∘ incl
  let A (x : σ → ℂ) := baseScalarRow197 (s:=s) (mark:=mark) (fanActualCore327 W w x)
  let g (x : σ → ℂ) := read (fanPackGraph321 (actualGraph156 D P k (W.map (eval x))))
  have hRat lam (_ : lam ≠ 0) :=
    fan_actual_intrinsic_denominator327 D P W h0 hL w incl lam mark read v₀
  obtain ⟨lam,hLam,den,num,hj,he⟩ := fan_actual_joint_regular_seed325 D P W vel E read hRead
    honto hDeriv mark F A hCore v₀ g (fun _ => rfl) hRat
  refine ⟨lam,hLam,fun Q hQ => ?_⟩
  obtain ⟨u,hu,hd,hEval,_⟩ :=
    fan_aligned_formal_record_of_seed304 den num Q hQ actual hActual ⟨Sum.elim 0 v₀,hj⟩
  have hh := funext (he u hd)
  exact ⟨u,hu,hh.symm ▸ hEval⟩

#print axioms fan_actual_whole_record_dominance328
end
end RectangularH3.FortyEight.SmallWide
