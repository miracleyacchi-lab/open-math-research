import FiveCorePhysicalPairEvaluation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial

/-- Finite row index of the original equation matrix, including harmless
zero rows for row slots which are not active in this ordered pair. -/
noncomputable instance physicalPairRow_fintype (a n m r h : ℕ) :
    Fintype (PhysicalPairRow a n m r h) :=
  Fintype.ofEquiv
    ((Fin r × Fin m) ⊕ ((Fin r × Fin a) ⊕ ((Fin a × Fin n × Fin h) ⊕
      (Fin a × Fin n × Fin m))))
    { toFun := fun
        | .inl (u,j) => .snd u j
        | .inr (.inl (u,i)) => .fst u i
        | .inr (.inr (.inl (i,j,k))) => .omitted i j k
        | .inr (.inr (.inr (i,j,l))) => .chosen i j l
      invFun := fun
        | .snd u j => .inl (u,j)
        | .fst u i => .inr (.inl (u,i))
        | .omitted i j k => .inr (.inr (.inl (i,j,k)))
        | .chosen i j l => .inr (.inr (.inr (i,j,l)))
      left_inv := by rintro (⟨u,j⟩ | (⟨u,i⟩ | (⟨i,j,k⟩ | ⟨i,j,l⟩))) <;> rfl
      right_inv := by intro r; cases r <;> rfl }

theorem physical_transpose_surj_of_inj {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ)
    (h : Function.Injective A.mulVec) : Function.Surjective Aᵀ.mulVec := by
  have hinj : Function.Injective A.mulVecLin := h
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let P := LinearMap.toMatrix' L
  have hP : P*A=1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply',
      hL, LinearMap.toMatrix'_id]
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.2 ⟨Pᵀ,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose hP

theorem physical_inj_of_transpose_surj {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (A : Matrix I J ℂ)
    (h : Function.Surjective Aᵀ.mulVec) : Function.Injective A.mulVec := by
  obtain ⟨L,hL⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 h
  have hP : Lᵀ*A=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hL
  intro u v huv
  have H := congrArg (fun q => Lᵀ *ᵥ q) huv
  simpa only [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec] using H

private theorem unit_anchor_mulVec (d : ℂ) :
    Matrix.mulVec (fun _ _ => d : Matrix Unit Unit ℂ) =
      (fun (v : Unit → ℂ) (_ : Unit) => d * v ()) := by
  funext v i
  cases i
  simp [Matrix.mulVec, dotProduct]

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a : ℕ} {n r h : G → ℕ}

def physicalPivotBlock {K : Type*} [CommRing K]
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b) : Matrix (Fin R) (Fin R) K :=
  (rawBlockRadials x y).submatrix id (e ∘ Sum.inl)

theorem physicalPivotBlock_map {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (x : Fin R → Fin a → K) (y : Fin R → Fin b → K)
    (e : Fin R ⊕ Fin H ≃ Fin a × Fin b) :
    (physicalPivotBlock x y e).map f =
      physicalPivotBlock (fun ν i => f (x ν i)) (fun ν j => f (y ν j)) e := by
  apply Matrix.ext
  intro i j
  exact f.map_mul _ _

/-- The existing simultaneous-surjectivity theorem on the actual physical
pivot family. Pairwise witnesses and base-pivot witnesses can each be
separate; the output is ONE point in the same shared original variables.
Both the input and the output tests use the quotient bases built by the
same physicalPivotCols, not arbitrary target coordinates. -/
theorem shared_physical_pair_and_pivot_witness {σ : Type*}
    (x : ∀ s, Fin (r s) → Fin a → MvPolynomial σ ℂ)
    (y : ∀ s, Fin (r s) → Fin (n s) → MvPolynomial σ ℂ)
    (e : ∀ s, Fin (r s) ⊕ Fin (h s) ≃ Fin a × Fin (n s))
    (selected : Fin a → Prop)
    (hlocal : ∀ s t, ∃ z : σ → ℂ,
      Function.Injective
        (physicalPairMatrix (fun g ν i => eval z (x g ν i)) (fun g ν j => eval z (y g ν j))
          (fun g => physicalBlockChart (fun ν i => eval z (x g ν i))
            (fun ν j => eval z (y g ν j)) (e g)) selected s t).mulVec)
    (hpivot : ∀ s, ∃ z : σ → ℂ,
      (physicalPivotBlock (fun ν i => eval z (x s ν i))
        (fun ν j => eval z (y s ν j)) (e s)).det ≠ 0) :
    ∃ z : σ → ℂ,
      (∀ s t, Function.Injective
        (physicalPairMatrix (fun g ν i => eval z (x g ν i)) (fun g ν j => eval z (y g ν j))
          (fun g => physicalBlockChart (fun ν i => eval z (x g ν i))
            (fun ν j => eval z (y g ν j)) (e g)) selected s t).mulVec) ∧
      (∀ s, (physicalPivotBlock (fun ν i => eval z (x s ν i))
        (fun ν j => eval z (y s ν j)) (e s)).det ≠ 0) := by
  classical
  let P := fun g => physicalBlockChart (x g) (y g) (e g)
  let B := fun g => physicalPivotBlock (x g) (y g) (e g)
  let K := (G × G) ⊕ G
  let II : K → Type := Sum.elim (fun st => Fin (r st.1) × Fin (h st.2)) (fun _ => Unit)
  let JJ : K → Type := Sum.elim
    (fun st => PhysicalPairRow a (n st.1) (n st.2) (r st.1) (h st.2)) (fun _ => Unit)
  let (k : K) : Fintype (II k) := by cases k <;> dsimp only [II,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let (k : K) : Fintype (JJ k) := by cases k <;> dsimp only [JJ,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let D : ∀ k : K, Matrix (II k) (JJ k) (MvPolynomial σ ℂ)
    | .inl (s,t) => (physicalPairOver x y P selected s t)ᵀ
    | .inr s => fun _ _ => (B s).det
  have hEach : ∀ k : K, ∃ z : σ → ℂ, Function.Surjective ((D k).map (eval z)).mulVec := by
    intro k
    rcases k with ⟨s,t⟩ | s
    · obtain ⟨z,hz⟩ := hlocal s t
      refine ⟨z,?_⟩
      change Function.Surjective (((physicalPairOver x y P selected s t)ᵀ).map (eval z)).mulVec
      rw [Matrix.transpose_map, physicalPairPolynomial_eval x y e selected s t]
      exact physical_transpose_surj_of_inj _ hz
    · obtain ⟨z,hz⟩ := hpivot s
      refine ⟨z,?_⟩
      change Function.Surjective (Matrix.mulVec (fun _ _ => eval z (B s).det : Matrix Unit Unit ℂ))
      rw [unit_anchor_mulVec]
      have hn : eval z (B s).det ≠ 0 := by
        rw [show eval z (B s).det = ((B s).map (eval z)).det from (eval z).map_det _]
        change (Matrix.det ((physicalPivotBlock (x s) (y s) (e s)).map (eval z))) ≠ 0
        rw [physicalPivotBlock_map]
        exact hz
      intro v
      refine ⟨fun _ => (eval z (B s).det)⁻¹ * v (),?_⟩
      funext i
      cases i
      change eval z (B s).det * ((eval z (B s).det)⁻¹ * v ()) = v ()
      rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  obtain ⟨z,hz⟩ := RectangularH3.Contact.simultaneous_surjective D hEach
  refine ⟨z,?_,?_⟩
  · intro s t
    have H := hz (Sum.inl (s,t))
    change Function.Surjective (((physicalPairOver x y P selected s t)ᵀ).map (eval z)).mulVec at H
    rw [Matrix.transpose_map,physicalPairPolynomial_eval x y e selected s t] at H
    exact physical_inj_of_transpose_surj _ H
  · intro s
    have H := hz (Sum.inr s)
    change Function.Surjective (Matrix.mulVec (fun _ _ => eval z (B s).det : Matrix Unit Unit ℂ)) at H
    rw [unit_anchor_mulVec] at H
    obtain ⟨u,hu⟩ := H (fun _ => (1:ℂ))
    have he := congrFun hu ()
    have hn : eval z (B s).det ≠ 0 := by
      intro h
      simp only [h,zero_mul,zero_ne_one] at he
    rw [show eval z (B s).det = ((B s).map (eval z)).det from (eval z).map_det _] at hn
    change (Matrix.det ((physicalPivotBlock (x s) (y s) (e s)).map (eval z))) ≠ 0 at hn
    rwa [physicalPivotBlock_map] at hn

#print axioms shared_physical_pair_and_pivot_witness
end RectangularH3.FiveCorePoles.Cotangent
