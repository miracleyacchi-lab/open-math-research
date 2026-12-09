import ResearchVerification.Friedland.OddSquareGrowth
import ResearchVerification.Friedland.OddBorderCoupledAssembly

/-! The odd first-axis width step with an even number of ordinary
old coordinates, using the exact old point count and one actual
coupled-coordinate point per group of at most four slices. -/

namespace ResearchVerification.Friedland.OddEvenOrdinaryGrowth

open scoped BigOperators Nat
open OddBorderCoupledAssembly OddBorderPairAssembly

theorem width_step (s m n : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hn : m-s=2*n)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let a := 2*s+1
  let g := a ⌈/⌉ 4
  let I := Fin a
  let G := Fin g
  let D := Fin n
  have ha : 1<a := by dsimp [a]; omega
  have hcap : a≤4*g :=
    (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  let _ : NeZero a := ⟨by omega⟩
  let next : I ≃ I := Equiv.addRight (1:I)
  have hnext (i : I) : next i≠i := by
    intro h
    change i+1=i at h
    have he : (1:I)=0 := add_left_cancel (h.trans (add_zero i).symm)
    have H := congrArg Fin.val he
    have h1 : (1:I).val=1 := by
      change 1%a=1
      exact Nat.mod_eq_of_lt ha
    rw [h1] at H
    simp at H
  let e : I → G × Fin 4 := fun i =>
    (⟨i.val/4,by have hi := i.isLt; omega⟩,⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  have he : Function.Injective e := by
    intro i j h
    have h1 := congrArg (fun q : G × Fin 4 => q.1.val) h
    have h2 := congrArg (fun q : G × Fin 4 => q.2.val) h
    change i.val/4=j.val/4 at h1
    change i.val%4=j.val%4 at h2
    apply Fin.ext
    omega
  let t : I → ℂ := fun i => ((i.val+1:ℕ):ℂ)
  let T : G → Fin 4 → ℝ := fun k j => ((4*k.val+j.val+1:ℕ):ℝ)
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    have H : i.val+1=j.val+1 := by
      dsimp [t] at h
      exact_mod_cast h
    omega
  have ht2 : Function.Injective (fun i => t i^2) := by
    intro i j h
    have H : (i.val+1)^2=(j.val+1)^2 := by
      dsimp [t] at h
      exact_mod_cast h
    apply Fin.ext
    by_contra hh
    rcases lt_or_gt_of_ne hh with hlt|hlt
    · have hlt' : (i.val+1)^2<(j.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    · have hlt' : (j.val+1)^2<(i.val+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
      omega
  have hTpos (k : G) (j : Fin 4) : 0<T k j := by
    dsimp [T]
    positivity
  have hTinj (k : G) : Function.Injective (T k) := by
    intro i j h
    apply Fin.ext
    have H : 4*k.val+i.val+1=4*k.val+j.val+1 := by
      dsimp [T] at h
      exact_mod_cast h
    omega
  have htT (i : I) : (T (e i).1 (e i).2:ℂ)=t i := by
    dsimp [T,e,t]
    have H : 4*(i.val/4)+i.val%4+1=i.val+1 := by omega
    exact_mod_cast H
  let W : G → I → ℂ := groupX e
  have hstar (p q : I → ℂ) (hrel : ∀ i,p i=t i^3*q i)
      (h0 : ∀ k, (∑ i,W k i*p i)=0)
      (h1 : ∀ k, (∑ i,t i*W k i*p i)=0)
      (h2 : ∀ k, (∑ i,W k i*q i)=0)
      (h3 : ∀ k, (∑ i,t i^2*W k i*q i)=0) : p=0 ∧ q=0 := by
    apply grouped_star_zero e he T hTpos hTinj p q
    · simpa only [htT] using hrel
    · exact h0
    · simpa only [htT] using h1
    · exact h2
    · simpa only [htT] using h3
  have hdet := assemble (D:=D) next hnext t t ht ht2 ht W hstar
  let R := (I × D) ⊕ G
  have hR : Fintype.card R≤SquareWidthAnchors.expected a m := by
    have H := OddSquareGrowth.odd_budget s m hs hm
    rw [hn] at H
    have H' := OddSquareGrowth.even_ordinary_budget s n
    change a*n+g=(a*(2*(2*n)+1)) ⌈/⌉ 4 at H'
    rw [← H'] at H
    simpa [R,I,D,G] using H
  have hD : Fintype.card (D × Fin 2)=m-s := by simp [D,hn,Nat.mul_comm]
  exact OddSquareGrowth.odd_width_step_of_detector s m hs hm hD hR t ht
    _ _ _ hdet hr hb

#print axioms width_step

end ResearchVerification.Friedland.OddEvenOrdinaryGrowth
