import MovingJets28
import KernelOrbit28

/-! Matrix equations of the actual pair tangent. At a common generic
    point every class in T_i ∩ S, including those chosen after the point,
    has a polynomial lift through it. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r : ℕ} {I : Type*} [Fintype I]

def pairEquation28 (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (i : Fin r) : Matrix I (Fin a ⊕ Fin b) (MvPolynomial (Marks25 r a b) ℂ) :=
  Matrix.of fun l => Sum.elim (fun k => ∑ j, F l j k * X (i, Sum.inr j))
    (fun j => ∑ k, F l j k * X (i, Sum.inl k))

omit [Fintype I] in
theorem pair_equation28 (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (i : Fin r) (z : Marks25 r a b → ℂ) (u : Fin a ⊕ Fin b → ℂ) :
    ((pairEquation28 F i).map (eval z)).mulVec u =
      sectionMap28 z F (pairMap28 z i (u ∘ Sum.inl,u ∘ Sum.inr)) := by
  funext l
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,pairEquation28,Matrix.map_apply,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,map_sum,map_mul,eval_X,Finset.sum_mul,
    sectionMap28,pairMap28,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
    mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

omit [Fintype I] in
theorem lift_value28 (i : Fin r) (w : Fin a ⊕ Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (z : Marks25 r a b → ℂ) :
    sectionValue28 z (liftSection28 i (w ∘ Sum.inl) (w ∘ Sum.inr)) =
      pairMap28 z i ((eval z ∘ w) ∘ Sum.inl,(eval z ∘ w) ∘ Sum.inr) := by
  funext j k
  simp [sectionValue28,liftSection28,pairMap28]

theorem through_contact28 (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (i : Fin r) (z : Marks25 r a b → ℂ)
    (hm : ∀ x, Gale.rankC ((pairEquation28 F i).map (eval x)) ≤
      Gale.rankC ((pairEquation28 F i).map (eval z)))
    (Y : Fin b → Fin a → ℂ)
    (hy : Y ∈ LinearMap.range (pairMap28 z i) ⊓ LinearMap.ker (sectionMap28 z F)) :
    ∃ (u : Fin a → MvPolynomial (Marks25 r a b) ℂ)
      (v : Fin b → MvPolynomial (Marks25 r a b) ℂ),
      sectionValue28 z (liftSection28 i u v) = Y ∧ sectionEq28 F (liftSection28 i u v) := by
  obtain ⟨⟨⟨x,y⟩,rfl⟩,hs⟩ := hy
  have h : ((pairEquation28 F i).map (eval z)).mulVec (Sum.elim x y) = 0 := by
    rw [pair_equation28]
    exact LinearMap.mem_ker.mp hs
  obtain ⟨w,hw,hg⟩ := section_at_max28 _ z hm _ h
  refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,?_,section_generic28 _ _ ?_⟩
  · rw [lift_value28,hw]
    rfl
  · apply hg.mono
    intro s hh
    rw [lift_value28,LinearMap.mem_ker]
    rw [pair_equation28] at hh
    exact hh

#print axioms pair_equation28
#print axioms lift_value28
#print axioms through_contact28
end
end RectangularH3.FortyEight
