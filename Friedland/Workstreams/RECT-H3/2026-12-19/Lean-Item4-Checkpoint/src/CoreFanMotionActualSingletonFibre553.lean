import CoreFanMotionSupportFibres552
import CoreFanFoldedWidthDimension529

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

theorem literal_support_singleton_fibre553 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (w g : ℕ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ inc)) *ᵥ (fun p => eval x (f p))=0)
    (hFull : (slices293 (fun p => eval x (f p))).rank=c)
    (h0 : finrank ℂ (actualCoefficient460 inc f x ∅)=w+g)
    (h1 : finrank ℂ (actualCoefficient460 inc f x {i})=g)
    (hImage : let m := literalMarkOf294 (x ∘ inc)
      let T := slices293 (fun p => eval x (f p))
      let A := (fixedPairMatrix364 m i).mulVecLin
      (actualCoefficient460 inc f x ∅).map A = (range T.mulVecLin).map A) :
    let m := literalMarkOf294 (x ∘ inc)
    let T := slices293 (fun p => eval x (f p))
    finrank ℂ ↥(range T.mulVecLin ⊓ seedPairSpace343 m i)=c-w := by
  dsimp only at hImage ⊢
  let m := literalMarkOf294 (x ∘ inc)
  let T := slices293 (fun p => eval x (f p))
  let A := (fixedPairMatrix364 m i).mulVecLin
  let Z := actualCoefficient460 inc f x ∅
  have hFib := (literal_support_fibre_width552 m T i
    (show literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 from hf)).2
  have hWidth := folded_width_dimension529 inc f x i
  have hDim := actual_coefficient_physical_width509 inc f x i
  dsimp only at hWidth hDim
  rw [h1,h0,← hWidth,hImage] at hDim
  have hW : finrank ℂ ((range T.mulVecLin).map A)=w := by
    change g+finrank ℂ ((range T.mulVecLin).map A)=w+g at hDim
    omega
  have hc : finrank ℂ (range T.mulVecLin)=c := hFull
  rwa [hW,hc] at hFib

#print axioms literal_support_singleton_fibre553
end
end RectangularH3.FortyEight.SmallWide
