import ResearchVerification.Friedland.OddSquareGrowth
import ResearchVerification.Friedland.OddBorderSmallMixed
import ResearchVerification.Friedland.OddMixedBlocks

/-! Odd first-axis width growth with an odd number of ordinary old
coordinates. A terminal 3- or 5-slice block and arbitrary four-slice
blocks supply the exact mixed detector, with no extra points beyond
the integer rank budget. -/

namespace ResearchVerification.Friedland.OddMixedGrowth

open scoped BigOperators Nat
open OddBorderMixedAssembly OddMixedBlocks

theorem reindex_detector {I J R : Type} [Fintype I] [Fintype J]
    (e : J ≃ I) (t : I → ℂ) (X : R → I → ℂ)
    (Y Z : R → Fin 2 → ℂ) (h : MixedDetector t X Y Z) :
    MixedDetector (fun i => t (e i)) (fun r i => X r (e i)) Y Z := by
  intro p q v w hrel h0 h1 h2 h3
  obtain ⟨hp,hq,hv,hw⟩ := h
    (fun i => p (e.symm i)) (fun i => q (e.symm i))
    (fun i => v (e.symm i)) (fun i => w (e.symm i))
    (fun i => by simpa using hrel (e.symm i))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h0 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i*X r i*(Z r 0*p (e.symm i)+Z r 1*v (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h1 r))
    (fun r => by
      have H := e.sum_comp (fun i => X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h2 r))
    (fun r => by
      have H := e.sum_comp (fun i => t i^2*X r i*(Y r 0*q (e.symm i)+Y r 1*w (e.symm i)))
      simp only [Equiv.symm_apply_apply] at H
      exact H.symm.trans (h3 r))
  exact ⟨funext fun i => by simpa using congrFun hp (e i),
    funext fun i => by simpa using congrFun hq (e i),
    funext fun i => by simpa using congrFun hv (e i),
    funext fun i => by simpa using congrFun hw (e i)⟩

/-- Index the terminal block first and then the four-slice blocks.
The assigned positive head slopes are distinct across every block. -/
def node (b g : ℕ) : Fin b ⊕ (Fin g × Fin 4) → ℕ
  | .inl i => i.val+1
  | .inr (k,i) => b+4*k.val+i.val+1

theorem node_injective (b g : ℕ) : Function.Injective (node b g) := by
  intro i j h
  rcases i with i|⟨k,i⟩ <;> rcases j with j|⟨l,j⟩
  · apply congrArg Sum.inl
    apply Fin.ext
    change i.val+1=j.val+1 at h
    omega
  · have hi := i.isLt
    change i.val+1=b+4*l.val+j.val+1 at h
    omega
  · have hj := j.isLt
    change b+4*k.val+i.val+1=j.val+1 at h
    omega
  · apply congrArg Sum.inr
    have hi := i.isLt
    have hj := j.isLt
    change b+4*k.val+i.val+1=b+4*l.val+j.val+1 at h
    have hk : k.val=l.val := by omega
    have hij : i.val=j.val := by omega
    exact Prod.ext (Fin.ext hk) (Fin.ext hij)

/-- Terminal block of size b with d old points, followed by g
four-slice blocks. The numerical inequality 4d <= 3b+3
is exactly what is needed for the rounded rank budget. -/
theorem width_step_of_terminal (s m n b d g : ℕ)
    (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) (hn : m-s=2*n+1)
    (ha : 2*s+1=b+4*g) (hd : 4*d ≤ 3*b+3)
    (X₀ : Fin d → Fin b → ℂ) (Y₀ Z₀ : Fin d → Fin 2 → ℂ)
    (h₀ : MixedDetector (fun i : Fin b => ((i.val+1:ℕ):ℂ)) X₀ Y₀ Z₀)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let I := Fin a
  let J := Fin b ⊕ (Fin g × Fin 4)
  let S := Fin d ⊕ (Fin g × Fin 3)
  let e : I ≃ J := Fintype.equivOfCardEq (by simp [I,J,a,ha,Nat.mul_comm])
  let t : I → ℂ := fun i => (node b g (e i):ℂ)
  let T (k : Fin g) (i : Fin 4) : ℝ := ((b+4*k.val+i.val+1:ℕ):ℝ)
  have hTpos (k : Fin g) (i : Fin 4) : 0<T k i := by
    dsimp [T]
    positivity
  have hTinj (k : Fin g) : Function.Injective (T k) := by
    intro i j h
    have H : b+4*k.val+i.val+1=b+4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    exact Fin.ext (by omega)
  have hf (k : Fin g) : MixedDetector
      (fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))
      (OddBorderSmallMixed.mixedX 4) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
    simpa [T] using OddBorderSmallMixed.four_detector (T k) (hTpos k) (hTinj k)
  have hprod := product_detector _ _ _ _ hf
  have hsum := sum_detector _ _ _ _ _ _ _ _ h₀ hprod
  have htJ : (fun i : J => (node b g i:ℂ)) =
      Sum.elim (fun i : Fin b => ((i.val+1:ℕ):ℂ))
        (prodT (fun k : Fin g => fun i : Fin 4 => ((b+4*k.val+i.val+1:ℕ):ℂ))) := by
    funext i
    rcases i with i|⟨k,i⟩ <;> rfl
  rw [← htJ] at hsum
  have hmixed := reindex_detector e _ _ _ _ hsum
  have ht : Function.Injective t := by
    intro i j h
    apply e.injective
    apply node_injective b g
    dsimp [t] at h
    exact_mod_cast h
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    apply e.injective
    apply node_injective b g
    have H : (node b g (e i))^2=(node b g (e j))^2 := by
      dsimp [t] at h
      exact_mod_cast h
    exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp H
  have ha1 : 1<a := by dsimp [a]; omega
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i ≠ i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha1
    rw [h1] at H
    simp at H
  have hdet := mixed_assemble (D:=Fin n) next hnext t t ht ht2 ht _ _ _ hmixed
  let R := (I × Fin n) ⊕ S
  have hbudget : Fintype.card R ≤ SquareWidthAnchors.expected a m := by
    have H := SquareWidthAnchors.expected_border_budget a m (by dsimp [a]; omega)
      (by exact hm)
    have hwidth : 2*m-a+2=4*n+3 := by dsimp [a]; omega
    rw [hwidth,show a*(4*n+3)=4*(a*n)+3*a by ring] at H
    have hd' : 4*(d+g*3) ≤ 3*a+3 := by dsimp [a]; omega
    have h : a*n+(d+g*3) ≤ SquareWidthAnchors.expected a m := by omega
    simpa [R,I,S] using h
  have hD : Fintype.card (Ordinary (Fin n))=m-s := by
    simp [Ordinary,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hbudget t ht
    _ _ _ hdet hr hb

theorem odd_ordinary_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n+1)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  by_cases h : (2*s+1)%4=3
  · let g := (2*s+1-3)/4
    have ha : 2*s+1=3+4*g := by dsimp [g]; omega
    let T : Fin 3 → ℝ := fun i => ((i.val+1:ℕ):ℝ)
    have ht (i : Fin 3) : 0<T i := by dsimp [T]; positivity
    have hinj : Function.Injective T := by
      intro i j h
      have H : i.val+1=j.val+1 := by
        dsimp [T] at h
        exact_mod_cast h
      exact Fin.ext (by omega)
    have H : MixedDetector (fun i : Fin 3 => ((i.val+1:ℕ):ℂ))
        (OddBorderSmallMixed.mixedX 3) OddBorderSmallMixed.mixedY OddBorderSmallMixed.mixedY := by
      simpa [T] using OddBorderSmallMixed.three_detector T ht hinj
    exact width_step_of_terminal s m n 3 3 g hs hm hn ha (by decide)
      _ _ _ H hr hb
  · let g := (2*s+1-5)/4
    have ha : 2*s+1=5+4*g := by dsimp [g]; omega
    have H : MixedDetector (fun i : Fin 5 => ((i.val+1:ℕ):ℂ))
        OddBorderFive.X OddBorderFive.Y OddBorderFive.Z := by
      have ht : OddBorderFive.T=(fun i : Fin 5 => ((i.val+1:ℕ):ℂ)) := by
        funext i
        simp [OddBorderFive.T,FiveSliceBorderGadget.slope]
      rw [← ht]
      exact five_detector
    exact width_step_of_terminal s m n 5 4 g hs hm hn ha (by decide)
      _ _ _ H hr hb

#print axioms odd_ordinary_step

end ResearchVerification.Friedland.OddMixedGrowth
