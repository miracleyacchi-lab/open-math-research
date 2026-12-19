import CoreFanWeightedActualAssembly487
import CoreFanMarkedPrefix488
import CoreFanActualLocalGrade488

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
open scoped TensorProduct
noncomputable section

/-- Feed the actual consecutive marked coefficient spaces and their
actual tensor generators into the common telescoping filtration. -/
theorem actual_marked_filtration491 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let Z := actualCoefficient460 Sum.inl (fanRawWord307 e) x
      let V := fun i => Z (originalMarkedPrefix488 r i)
      ∀ (S : Type*) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
        (B : Fin r → Submodule ℂ S) (n w g t : ℕ), n<r →
        V n=⊥ → finrank ℂ (V 0)=w+g → finrank ℂ (V 1)=g →
        (∀ j, omittedContact453 B j=⊤) →
        (∀ i<n, V i≠⊥ →
          i*t≤finrank ℂ ↥(⨆ p : originalMarkedPrefix488 r i, B p.val)) →
        g*finrank ℂ S+g*t≤
          finrank ℂ (labelledContactTensor403 (fun j => Z {j}) B)) := by
  classical
  apply ((actual_local_grade488 e hD).and (actual_coefficient_exchange482 e hD)).mono
  intro x hx
  dsimp only
  intro S _ _ _ B n w g t hn hEnd h0 h1 hO hExact
  let Z := actualCoefficient460 Sum.inl (fanRawWord307 e) x
  let P := originalMarkedPrefix488 r
  let V := fun i => Z (P i)
  let j (i : ℕ) : Fin r := if hi : i<r then ⟨i,hi⟩ else ⟨0,by omega⟩
  let M := labelledContactTensor403 (fun p => Z {p}) B
  have hj (i : ℕ) (hi : i<r) : (j i).val=i := by simp [j,hi]
  have hFresh (i : ℕ) (hi : i<r) : j i∉P i := by simp [P,originalMarkedPrefix488,hj i hi]
  have hNext (i : ℕ) (hi : i<r) : P (i+1)=insert (j i) (P i) := by
    simpa [j,hi,P] using original_marked_prefix_succ488 hi
  have hOther (i : ℕ) (hi : i<n) : j (i+1)∉P i := by
    have h₁ : i+1<r := by omega
    simp [P,originalMarkedPrefix488,hj _ h₁]
  have hMono (i : ℕ) (hi : i<n) :
      (finrank ℂ (V (i+1)):ℝ)-finrank ℂ (V (i+2)) ≤
      (finrank ℂ (V i):ℝ)-finrank ℂ (V (i+1)) := by
    have h₀ : i<r := by omega
    have h₁ : i+1<r := by omega
    have h := (hx.2 (P i) (j i) (j (i+1)) (hFresh i h₀) (hOther i hi)).1
    rw [← hNext i h₀,← hNext (i+1) h₁] at h
    exact h
  let C (i : ℕ) := ⨆ p : P i, B p.val
  apply weighted_actual_filtration487 M n w g t V C
    (original_marked_prefix_antitone488 Sum.inl (fanRawWord307 e) x)
    hEnd h0 h1 hMono hExact
  intro i hi
  have h₀ : i<r := by omega
  have h₁ : i+1<r := by omega
  have hne : j (i+1)≠j i := by
    intro he
    have hv := congrArg Fin.val he
    rw [hj _ h₁,hj _ h₀] at hv
    omega
  have h := hx.1 S B (P i) (j i) (j (i+1)) (hFresh i h₀) (hOther i hi) hne (hO (j i))
  dsimp only at h
  rw [← hNext i h₀,← hNext (i+1) h₁] at h
  exact h

#print axioms actual_marked_filtration491
end
end RectangularH3.FortyEight.SmallWide
