import CoreFanWeightedRelationReadout376

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
open scoped Matrix BigOperators
noncomputable section
variable {a b c r : ℕ} {σ T : Type*} [Fintype T] [DecidableEq T]

theorem fan_weighted_relation_tangent393
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (t : T → Fin r) (x : σ → ℂ) (u : FanRelCols372 T a b c r → ℂ)
    (h : (fanWeightedActualRel372 e f t).map (eval x)*ᵥu=0) (i : T) :
    let v := ((contactImagePoly300 (c:=c) (t i)).map (eval (x ∘ e))) *ᵥ
      (fun j => u (.inl (i,j)))
    v∈extendedContact308 e f x ∧
      v∈range ((extendedPair308 (c:=c) e (t i)).map (eval x)).mulVecLin := by
  dsimp only
  constructor
  · unfold extendedContact308 actualContactSum302
    apply (le_sup_left :
      (⨆ j : Fin r, (ker ((literalBorder300 j (fun z => C (eval x (f z)))).map (eval (x ∘ e))).mulVecLin).map
        ((contactImagePoly300 j).map (eval (x ∘ e))).mulVecLin) ≤ _) 
    apply (le_iSup (fun j : Fin r => (ker ((literalBorder300 j (fun z => C (eval x (f z)))).map (eval (x ∘ e))).mulVecLin).map
        ((contactImagePoly300 j).map (eval (x ∘ e))).mulVecLin) (t i))
    refine ⟨_,mem_ker.mpr ?_,rfl⟩
    rw [← extendedBorder_eval308 e f (t i) x]
    exact ((fan_weighted_relation_kernel376 e f t x u).mp h).1 i
  · rw [extendedPair_eval308]
    refine ⟨fun j => u (.inl (i,.inl j)),?_⟩
    funext p
    rw [show ((pairPoly300 (c:=c) (t i)).map (eval (x ∘ e))).mulVecLin
          (fun j => u (.inl (i,.inl j))) p =
        ((pairPoly300 (c:=c) (t i)).map (eval (x ∘ e)) *ᵥ
          (fun j => u (.inl (i,.inl j)))) p from rfl]
    rw [pair_tangent_eval300,contact_image_eval300]

#print axioms fan_weighted_relation_tangent393
end
end RectangularH3.FortyEight.SmallWide
