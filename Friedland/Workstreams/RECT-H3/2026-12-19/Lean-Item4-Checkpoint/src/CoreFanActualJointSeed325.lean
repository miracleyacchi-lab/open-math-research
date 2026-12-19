import CoreFanJointSplitReadout324
import CoreFanJointSource311

/-! A full regular rank seed for the literal split source, using exactly
the horizontal graph derivatives of the common W chart and the vertical
slot readout. Intrinsic graph coordinates remove the redundant ambient
entries before the rank argument. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module LinearMap
noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s h B : ℕ}
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

abbrev JointPrivate325 (mark : Fin k ↪ Fin p) (s h B : ℕ) :=
  ReserveNonmark192 mark s × (Fin h × Fin B)

def fanScalarChart325 (mark : Fin k ↪ Fin p) (lam : ℂ)
    (F : Fin h → Matrix (Out149 q) (Fin B) ℂ)
    (A : ReserveNonmark192 mark s → Matrix (Out149 q) (Fin B) ℂ) :
    (JointPrivate325 mark s h B → ℂ) →ₗ[ℂ] (ReserveNonmark192 mark s × Out149 q → ℂ) :=
  fanSlotCurry322.symm.toLinearMap.comp
    ((fanScalarVelocity281 lam F A).comp fanSlotCurry322.toLinearMap)

theorem fan_literal_graph_seed325 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (vel : Basis σ ℂ (coreVelocities154 D))
    (E : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)) ≃ₗ[ℂ] (κ → ℂ))
    (read : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hRead : ∀ z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)),
      read (fanPackGraph321 z.val) = E z)
    (honto : Function.Surjective (graphDifferential154 D (markedProject156 D P k)))
    (hDeriv : ∀ a i j d,
      HasDerivAt (fun t : ℂ =>
        actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
        (((graphDifferential154 D (markedProject156 D P k)) (vel a)).val i j d) 0) :
    ∃ A : Matrix κ σ ℂ, Function.Surjective A.mulVec ∧
      ∀ i j, HasDerivAt (fun t => read
        (fanPackGraph321 (actualGraph156 D P k (W.map (eval (Function.update 0 j t))))) i)
        (A i j) 0 := by
  let L := graphDifferential154 D (markedProject156 D P k)
  let A : Matrix κ σ ℂ := Matrix.of fun i j => E (L (vel j)) i
  refine ⟨A,fan_matrix_of_basis_onto322 vel L E honto,?_⟩
  intro i j
  have h := fan_linear_comp_partials322 read
    (fun t => fanPackGraph321 (actualGraph156 D P k (W.map (eval (Function.update 0 j t)))))
    (fanPackGraph321 (L (vel j)).val) 0 (fun z => hDeriv j z.1 z.2.1 z.2.2) i
  have hE := congrFun (hRead (L (vel j))) i
  change HasDerivAt (fun t => read
    (fanPackGraph321 (actualGraph156 D P k (W.map (eval (Function.update 0 j t))))) i)
    (E (L (vel j)) i) 0
  rwa [← hE]

theorem fan_actual_joint_regular_seed325 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (vel : Basis σ ℂ (coreVelocities154 D))
    (E : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)) ≃ₗ[ℂ] (κ → ℂ))
    (read : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hRead : ∀ z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D P k)),
      read (fanPackGraph321 z.val) = E z)
    (honto : Function.Surjective (graphDifferential154 D (markedProject156 D P k)))
    (hDeriv : ∀ a i j d,
      HasDerivAt (fun t : ℂ =>
        actualGraph156 D P k (W.map (eval (Function.update 0 a t))) i j d)
        (((graphDifferential154 D (markedProject156 D P k)) (vel a)).val i j d) 0)
    (mark : Fin k ↪ Fin p)
    (F : (σ → ℂ) → Fin h → Matrix (Out149 q) (Fin B) ℂ)
    (A : (σ → ℂ) → ReserveNonmark192 mark s → Matrix (Out149 q) (Fin B) ℂ)
    (hCore : Function.Surjective
      (Matrix.of (fun j (v : Fin h × Fin B) => F 0 v.1 j v.2)).mulVec)
    (v₀ : JointPrivate325 mark s h B → ℂ)
    (g : (σ → ℂ) → κ → ℂ)
    (hg : ∀ z, g z = read (fanPackGraph321 (actualGraph156 D P k (W.map (eval z)))))
    (rat : ∀ lam : ℂ, lam ≠ 0 →
      ∃ den : MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
        ∃ num : κ ⊕ (ReserveNonmark192 mark s × Out149 q) →
            MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
          eval (Sum.elim 0 v₀) den ≠ 0 ∧
          ∀ z, eval z den ≠ 0 → ∀ i,
            fanSplitReadout324 g (fun x => fanScalarChart325 mark lam (F x) (A x)) z i =
              eval z (num i) / eval z den) :
    ∃ lam : ℂ, lam ≠ 0 ∧
      ∃ den : MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
        ∃ num : κ ⊕ (ReserveNonmark192 mark s × Out149 q) →
            MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
          (eval (Sum.elim 0 v₀) den ≠ 0 ∧
            Function.Surjective (fanRecordJac286 den num (Sum.elim 0 v₀)).mulVec) ∧
          ∀ z, eval z den ≠ 0 → ∀ i,
            fanSplitReadout324 g (fun x => fanScalarChart325 mark lam (F x) (A x)) z i =
              eval z (num i) / eval z den := by
  classical
  obtain ⟨Gm,hGm,hGraph⟩ := fan_literal_graph_seed325 D P W vel E read hRead honto hDeriv
  obtain ⟨lam,hLam,hS⟩ := fan_scalar_velocity_onto281 (F 0) (A 0) hCore
  obtain ⟨den,num,hd,he⟩ := rat lam hLam
  refine ⟨lam,hLam,den,num,⟨hd,?_⟩,he⟩
  apply fan_split_rational_record_seed324 den num g
    (fun x => fanScalarChart325 mark lam (F x) (A x))
    (Sum.elim 0 v₀) hd he Gm hGm
  · change Function.Surjective (fanScalarChart325 mark lam (F 0) (A 0))
    exact fanSlotCurry322.symm.surjective.comp (hS.comp fanSlotCurry322.surjective)
  · intro i j
    have hZero : Sum.elim (0 : σ → ℂ) v₀ ∘ Sum.inl = (0 : σ → ℂ) := rfl
    simpa only [hg,hZero,Sum.elim_inl,Pi.zero_apply] using hGraph i j

#print axioms fan_literal_graph_seed325
#print axioms fan_actual_joint_regular_seed325
end
end RectangularH3.FortyEight.SmallWide
