import CoreFanWeightedRadialAnnihilation386
import CoreFanWeightedFlagRows387
import CoreFanWeightedArcSections388
import CoreFanWeightedArcEval389
import CoreFanWeightedEliminateJet390
import CoreFanWeightedStackSplit391

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Contact
open scoped Matrix Polynomial BigOperators
noncomputable section
variable {a b c r : ℕ} {J T : Type*} [Fintype T]
local notation "A" => Arm293 a b c r
local notation "V" => (Fin a × Fin b → ℂ)

theorem fan_weighted_actual_move392
    (f : Fiber293 a b c → MvPolynomial (A ⊕ J) ℂ)
    (t : T → Fin r) :
    Generic (fun x : A ⊕ J → ℂ =>
      ∀ (o : Fin r), o ∉ Set.range t →
      ∀ (g : V) (U : T → V) (s : Fin r → ℂ),
        (∀ i, dotProductEquiv ℂ (Fin a × Fin b) g ∈
          (extendedContact308 Sum.inl f x).dualAnnihilator ⊓
          (range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin).dualAnnihilator) →
        dotProductEquiv ℂ (Fin a × Fin b) g ∈ (extendedContact308 Sum.inl f x).dualAnnihilator →
        (∀ i, U i ∈ extendedContact308 Sum.inl f x ∧
          U i ∈ range ((extendedPair308 (c:=c) Sum.inl (t i)).map (eval x)).mulVecLin) →
        (∑ i, U i)= ∑ j, s j • literalRadial302 (x ∘ Sum.inl) j →
        s o ≠ 0 →
        ∀ v : Fin b → ℂ, g ⬝ᵥ (fun p => x (.inl (o,.inl p.1))*v p.2)=0) := by
  classical
  obtain ⟨d,B,D,hD,hflag⟩ := fan_weighted_flag_matrix382 Sum.inl f
  apply ((show Generic (fun x : A ⊕ J → ℂ => eval x D≠0) from ⟨D,hD,fun _ h => h⟩).and
    (fan_weighted_arc_sections388 (c:=c) Sum.inl B)).mono
  intro x hx o ho g U s hg hg0 hU hrel hso v
  let q := fanWeightedOutsideArc384 x o v
  let φ := eval₂Hom Polynomial.C q
  have hq : (fun j => (q j).eval 0)=x := fan_weighted_outside_arc_base384 x o v
  have hbase := hflag x hx.1
  obtain ⟨G,hG,hBG,hs⟩ := hx.2 q hq g ((hbase.1 g).mpr hg0)
  choose Gi hGi hBGi using fun i => hs (t i) ((hbase.2 (t i) g).mpr (hg i))
  have hBeval : (B.map φ).map (fun p => p.coeff 0)=B.map (eval x) := by
    ext i j
    change (eval₂Hom Polynomial.C q (B i j)).coeff 0=eval x (B i j)
    rw [Polynomial.coeff_zero_eq_eval_zero,fan_weighted_eval_arc381,hq]
  have hG0 : fanWeightedCoeff380 0 G=g := by
    funext j; exact (Polynomial.coeff_zero_eq_eval_zero _).trans (congrFun hG j)
  rw [← hG0]
  apply fan_weighted_eliminate_jet390 x o v (B.map φ) G Gi U s hBG
    (fun i => (fan_weighted_stack_split391 Sum.inl B (t i) φ (Gi i) (hBGi i)).1)
  · intro i
    rw [hG0]
    funext j; exact (Polynomial.coeff_zero_eq_eval_zero _).trans (congrFun (hGi i) j)
  · intro i
    rw [hBeval,fan_weighted_flag_row_space387 _ _ hbase.1]
    exact (hU i).1
  · intro i
    apply fan_weighted_selected_annihilation385 x o (t i) (fun h => ho ⟨i,h⟩) v D hx.1 (Gi i) (U i) (hU i).2
    intro u
    dsimp only
    intro _
    exact (fan_weighted_stack_split391 Sum.inl B (t i) (eval _) _
      (fan_weighted_kernel_eval389 _ q _ (hBGi i) u)).2
  · intro j
    apply fan_weighted_radial_annihilation386 x o j v D hx.1 f G
    intro u
    dsimp only
    intro hu
    exact ((hflag _ hu).1 _).mp (fan_weighted_kernel_eval389 B q G hBG u)
  · exact hrel
  · exact hso

#print axioms fan_weighted_actual_move392
end
end RectangularH3.FortyEight.SmallWide
