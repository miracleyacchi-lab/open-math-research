import CoreFanNestedDerivative590
import CoreFanPinnedPhysicalCancellation588

namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter LinearMap
open scoped Topology
noncomputable section

/-- The same outer jet is used for every owned cell, and the only extra
coordinates are the g-to-w inner jets. Arbitrary basis jets of the actual
inner sections vanish in the retained tests. -/
theorem common_high_flag_jet591 {Q C : Type} [Fintype Q] [DecidableEq Q] {E k w g : ℕ}
    (owner : C → Fin k) (p dp : C → Q → ℂ)
    (Z : Matrix Q (Fin (w+g)) ℂ) (V : Matrix Q (Fin (E-(w+g))) ℂ)
    (L : Matrix (Fin (w+g)) Q ℂ) (π : Matrix (Fin (E-(w+g))) Q ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (K : Fin k → Matrix (Fin (w+g)) (Fin w) ℂ)
    (R : Fin k → Matrix (Fin g) (Fin (w+g)) ℂ)
    (S : Fin k → Matrix (Fin w) (Fin (w+g)) ℂ)
    (dZ : Matrix Q (Fin (w+g)) ℂ) (dH : Fin k → Matrix Q (Fin g) ℂ)
    (hOuter : Z*L+V*π=1) (hInner : ∀ i, B i*R i+K i*S i=1)
    (hRel : ∀ i, π*dH i=(π*dZ)*B i)
    (hBase : ∀ c j, p c ⬝ᵥ (Z*B (owner c)).col j=0)
    (hCancel : ∀ c j, dp c ⬝ᵥ (Z*B (owner c)).col j + p c ⬝ᵥ (dH (owner c)).col j=0) :
    ∃ X : FanFlagCoords277 ℂ k w g E, X.1=π*dZ ∧
      coreCellLinearize275 owner
        (fanHighTest354 (fun a q => Z q a) (fun i j a => B i a j))
        (fanHighMotion354 owner p (fun a q => Z q a) (fun l q => V q l)
          (fun i j a => B i a j) (fun i d a => K i a d)) (dp,X)=0 := by
  classical
  let X : FanFlagCoords277 ℂ k w g E := (π*dZ,fun i => S i*L*dH i)
  let G (i : Fin k) := R i*L*dH i
  have h := fun i => nested_flag_jet_split589 Z V L π (B i) (K i) (R i) (S i) dZ (dH i)
    hOuter (hInner i) (hRel i)
  refine ⟨X,rfl,?_⟩
  funext c j
  have he := nested_flag_jet_evaluation589 Z V B K X G dH h (p c) (owner c) j (hBase c)
  have hc := hCancel c j
  rw [he] at hc
  change (∑ q, dp c q * (∑ a, B (owner c) a j * Z q a)) +
    (∑ q, p c q * fanHighCovectorJet354 (fun a q => Z q a) (fun l q => V q l)
      (fun i j a => B i a j) (fun i d a => K i a d) X (owner c) j q) = 0
  simpa only [dotProduct,Matrix.col,Matrix.transpose_apply,Matrix.mul_apply,mul_comm] using hc

#print axioms common_high_flag_jet591
end
end RectangularH3.FortyEight.SmallWide
