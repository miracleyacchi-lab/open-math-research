import FullActive28
import JacobianJet28

/-! Maximal Jacobian rank forces each individual pair component of each
    true relation, with *arbitrary* third factor, into the image. -/
namespace RectangularH3.FortyEight
open Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def thirdSlice28 (a b : ℕ) (k : Fin c) :
    (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun v p := if p.2.2 = k then v p.2.1 p.1 else 0
  map_add' u v := by
    funext p
    by_cases h : p.2.2 = k <;> simp [h]
  map_smul' u v := by
    funext p
    by_cases h : p.2.2 = k <;> simp [h]

theorem jac_third28 (z : TripleMarks28 r a b c → ℂ) (u : Vel28 r a b c → ℂ)
    (t : Fin r) (k : Fin c) :
    (((jac28 r a b c).map (pderiv (.inr (t,k)))).map (eval z)).mulVec u =
      thirdSlice28 a b k (component28 z t u) := by
  funext ⟨i,j,l⟩
  change (∑ s : Vel28 r a b c, eval z (pderiv (.inr (t,k)) (jac28 r a b c (i,j,l) s))*u s) =
    if l = k then component28 z t u j i else 0
  rw [Fintype.sum_prod_type]
  by_cases h : l = k
  · subst l
    simp [Fintype.sum_sum_type,jac28,pderiv_X,apply_ite,ite_mul,
      Finset.sum_add_distrib,component28,pairMap28]
    simp only [Pi.single_apply,Sum.inr.injEq,Prod.mk.injEq,and_true]
    simp [apply_ite,ite_mul]
    ring
  · simp [h,Fintype.sum_sum_type,jac28,pderiv_X,apply_ite]

def jacImage28 (z : TripleMarks28 r a b c → ℂ) :=
  LinearMap.range ((jac28 r a b c).map (eval z)).mulVecLin

theorem slice_radial28 (z : TripleMarks28 r a b c → ℂ) (t : Fin r) (k : Fin c) :
    thirdSlice28 a b k (Radial25 (z ∘ Sum.inl) t) ∈ jacImage28 z := by
  refine ⟨Pi.single (t,.inr (.inr k)) 1,?_⟩
  funext ⟨i,j,l⟩
  change ((jac28 r a b c).map (eval z)).mulVec _ (i,j,l) = _
  rw [jac_action28]
  by_cases h : l = k
  · subst l
    simp [Pi.single_apply,thirdSlice28,Radial25,mul_ite]
    ring
  · simp [thirdSlice28,h]

theorem slice_contact28 (z : TripleMarks28 r a b c → ℂ)
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z))) (k : Fin c) :
    trueSpace28 z ≤ (jacImage28 z).comap (thirdSlice28 a b k) := by
  refine sup_le (Submodule.span_le.mpr ?_) (iSup_le ?_)
  · rintro _ ⟨t,rfl⟩
    exact slice_radial28 z t k
  · intro t
    rintro _ ⟨u,hu,rfl⟩
    rw [Submodule.mem_comap,← jac_third28]
    exact jet_range28 _ z hm _ u (LinearMap.mem_ker.mp hu)

#print axioms jac_third28
#print axioms slice_radial28
#print axioms slice_contact28
end
end RectangularH3.FortyEight
