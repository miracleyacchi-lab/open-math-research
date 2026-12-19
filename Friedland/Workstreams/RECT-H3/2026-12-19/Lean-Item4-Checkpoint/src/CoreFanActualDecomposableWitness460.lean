import CoreFanActualDecomposableLocal459

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module ContactMotion340 RectangularH3.Projective.MotionLift
theorem actual_decomposable_contact_witness460 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank)
    (w₀ : Fin a × Fin b → ℂ) (t₀ : Fin c → ℂ)
    (he : slices293 (fun j => eval x (f j)) *ᵥ t₀ = 0)
    (hw₀ : ∀ t : Fin c → ℂ, w₀ ⬝ᵥ (slices293 (fun j => eval x (f j)) *ᵥ t) = 0)
    :
    ∃ v : Arm293 a b c r → ℂ,
    (literalJac293 (literalMarkOf294 (x ∘ e))).transpose *ᵥ v =
      (fun q => w₀ q.1 * t₀ q.2) ∧ ∀ i : Fin r,
    let p := fun k : PairArm300 a b => v (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k)
    let m := literalMarkOf294 (x ∘ e)
    let G := slices293 (fun j => eval x (f j))
    (literalPairMatrix362 m i *ᵥ p) ∈ contactImage132
      (literalBorderFirst365 m G i) (literalBorderHess365 m G i) (literalPairMatrix362 m i).mulVecLin := by
  let u := x ∘ e
  let m := literalMarkOf294 u
  let g : Fiber293 a b c → ℂ := fun i => eval x (f i)
  let M : Matrix (Fiber293 a b c) Unit ℂ := Matrix.of fun p _ => g p
  have hJ (n : Mark293 a b c r) : actualJacobian139 n.x n.y n.z = literalJac293 n := by
    apply Matrix.ext
    rintro ⟨j,s⟩ ⟨⟨k,l⟩,o⟩
    rcases s with s | (s|s) <;> simp [actualJacobian139,literalJac293]
  have hMat (n : Mark293 a b c r) (A : Matrix (Fiber293 a b c) Unit ℂ) :
      actualJacobian139 n.x n.y n.z * A = 0 ↔ literalJac293 n *ᵥ (fun p => A p ()) = 0 := by
    rw [hJ]
    constructor
    · intro h
      funext j
      exact congrFun (congrFun h j) ()
    · intro h
      ext j k
      cases k
      exact congrFun h j
  obtain ⟨v,hv⟩ := coordinate_nonfull_lift139 (actualJacobian139 m.x m.y m.z) M
    ((hMat _ _).mpr hf) (fun A hA => hSupp m (fun p => A p ()) rfl ((hMat m A).mp hA))
    w₀ t₀ he hw₀
  rw [hJ m] at hv
  exact ⟨v,hv,fun i => actual_decomposable_lift_local459 e f x hf hRank hSupp w₀ t₀ he hw₀ v hv i⟩

#print axioms actual_decomposable_contact_witness460
end RectangularH3.FortyEight.SmallWide
