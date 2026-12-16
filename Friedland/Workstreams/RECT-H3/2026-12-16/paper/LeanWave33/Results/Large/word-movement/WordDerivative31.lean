import OrbitKernel31
import WordMotion31

/-! Differentiate a polynomial Jacobian relation only in third-mark
    coordinates. The pair tangent and radial spans remain fixed. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial Matrix
noncomputable section
variable {r a b c : ℕ}

def wordJet31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (t : Fin r) (k : Fin c) : Vel28 r a b c → ℂ :=
  fun j => -eval z (pderiv (.inr (t,k)) (u j))

theorem derived_jac31 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (z : TripleMarks28 r a b c → ℂ) (t : Fin r) (k : Fin c) :
    ((jac28 r a b c).map (eval z)).mulVec (wordJet31 u z t k) =
      thirdSlice28 a b k (component28 z t (eval z ∘ u)) := by
  have hg : Contact.Generic (fun x => ((jac28 r a b c).map (eval x)).mulVec (eval x ∘ u) = 0) :=
    ⟨1,one_ne_zero,fun x _ => LinearMap.mem_ker.mp (hu x)⟩
  have h := kernel_identity28 _ _ hg
  rw [← jac_third28]
  funext p
  have he : ∑ j, jac28 r a b c p j * u j = 0 := congrFun h p
  have he' := congrArg (eval z) (congrArg (pderiv (Sum.inr (t,k))) he)
  simp only [map_sum,pderiv_mul,map_add,map_mul,map_zero,Finset.sum_add_distrib] at he'
  change (∑ j, eval z (jac28 r a b c p j) * (-eval z (pderiv (Sum.inr (t,k)) (u j)))) = _
  simp only [mul_neg,Finset.sum_neg_distrib]
  exact neg_eq_of_add_eq_zero_left he'

def combine31 (z : TripleMarks28 r a b c → ℂ) :
    (Fin r → PairQ31 z) →ₗ[ℂ] (Fin c → PairQ31 z) :=
  LinearMap.pi fun k => ∑ i, zMark29 z i k • LinearMap.proj i

theorem combine_apply31 (z : TripleMarks28 r a b c → ℂ)
    (Y : Fin r → PairQ31 z) (k : Fin c) :
    combine31 z Y k = ∑ i, zMark29 z i k • Y i := by
  simp only [combine31,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply]

theorem combine_word31 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (z : TripleMarks28 r a b c → ℂ) : combine31 z (wordY31 u z) = 0 := by
  funext k
  rw [combine_apply31]
  have h := (Submodule.Quotient.mk_eq_zero (radialSpan28 z)).mpr
    (contracted_radial29 z _ (hu z) (LinearMap.proj k))
  change (radialSpan28 z).mkQ (∑ i, zMark29 z i k • component28 z i (eval z ∘ u)) = 0 at h
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem combine_slice31 (z : TripleMarks28 r a b c → ℂ)
    (v : Vel28 r a b c → ℂ) (k : Fin c) (Y : Pair31 a b)
    (h : ((jac28 r a b c).map (eval z)).mulVec v = thirdSlice28 a b k Y) :
    combine31 z (fun i => (radialSpan28 z).mkQ (component28 z i v)) =
      Pi.single k ((radialSpan28 z).mkQ Y) := by
  funext l
  let R := Radial25 (z ∘ Sum.inl)
  let W := ∑ i, v (i,.inr (.inr l)) • R i
  have hw : W ∈ radialSpan28 z := (radialSpan28 z).sum_mem
    fun i _ => (radialSpan28 z).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have he : (∑ i, zMark29 z i l • component28 z i v) + W = if l=k then Y else 0 := by
    funext j x
    have hp := congrFun h (x,j,l)
    rw [jac_action28] at hp
    unfold W
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ite_apply,Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) hp
    intro i _
    simp [R,zMark29,component28,pairMap28,Radial25]
    ring
  have hw' : (radialSpan28 z).mkQ W = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
  have hq := congrArg (radialSpan28 z).mkQ he
  rw [map_add,hw',add_zero,map_sum] at hq
  simp only [map_smul] at hq
  rw [combine_apply31,hq,Pi.single_apply]
  by_cases hl : l = k <;> simp [hl]

#print axioms derived_jac31
#print axioms combine_apply31
#print axioms combine_word31
#print axioms combine_slice31
end
end RectangularH3.FortyEight

/-! Move the span of the chosen kernel word in third coordinates.
    The descent map is shared across labels, and its source is the
    ambient pair space modulo every radial mark. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {r a b c : ℕ}

theorem word_descent31 {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (Q S : Submodule ℂ V)
    (F B : V →ₗ[ℂ] W) (hF : S = LinearMap.ker F) (hB : Q ≤ LinearMap.ker B) :
    ∃ D : (V ⧸ Q) →ₗ[ℂ] ((V ⧸ Q) ⧸ S.map Q.mkQ),
      ∀ x y, B x = F y → D (Q.mkQ x) = (S.map Q.mkQ).mkQ (Q.mkQ y) := by
  let P := S.map Q.mkQ
  let f := S.liftQ F hF.le
  have hf : LinearMap.ker f = ⊥ := Submodule.ker_liftQ_eq_bot' _ _ hF
  have hq : S ≤ LinearMap.ker (P.mkQ.comp Q.mkQ) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨x,hx,rfl⟩
  let g := S.liftQ _ hq
  refine ⟨g.comp (f.leftInverse.comp (Q.liftQ B hB)),?_⟩
  intro x y he
  change g (f.leftInverse (B x)) = g (S.mkQ y)
  rw [he]
  exact congrArg g (LinearMap.leftInverse_apply_of_inj hf (S.mkQ y))

def wordSpanQ31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) :=
  (wordSpace31 u z).map (radialSpan28 z).mkQ

def tangentQ31 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  (LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (radialSpan28 z).mkQ

theorem word_jet_value31 (u : KernelWord31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (t : Fin r) (k : Fin c) (i : Fin r) :
    component28 z i (wordJet31 u z t k) =
      -sectionJet28 z (.inr (t,k)) (wordPoly31 u i) := by
  funext y x
  simp [component28,pairMap28,wordJet31,sectionJet28,wordPoly31]
  ring

theorem word_compatible31 (u : KernelWord31 r a b c)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (t : Fin r) (k : Fin c) :
    (fun i => (radialSpan28 z).mkQ (component28 z i (wordJet31 u z t k))) ∈
      compatible31 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) := by
  let d : TripleMarks28 r a b c := .inr (t,k)
  have hR (i) : sectionEq28 F (radPoly31 a b c i) := by
    apply section_generic28
    apply hF.mono
    intro x hx
    rw [hx,rad_value31]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  have hX (i) : sectionEq28 F (wordPoly31 u i) := by
    apply section_generic28
    apply hF.mono
    intro x hx
    rw [hx,word_value31]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))
  have hr : radialSpan28 z ≤ LinearMap.ker (-sectionDeriv28 z d F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.neg_apply,← rad_value31 z i,section_equations28 _ _ _ _ (hR i)]
    have he : sectionJet28 z d (radPoly31 a b c i) = 0 := by
      funext y x
      simp [sectionJet28,radPoly31,d]
    rw [he,map_zero,neg_zero]
  obtain ⟨D,hD⟩ := word_descent31 _ _ _ _ hz.symm hr
  refine ⟨fun i => ⟨_,in_tangent30 _ _ _,rfl⟩,D,?_⟩
  intro i
  apply hD
  rw [LinearMap.neg_apply,← word_value31 u z i,section_equations28 _ _ _ _ (hX i),
    word_jet_value31,map_neg]

#print axioms word_descent31
#print axioms word_jet_value31
#print axioms word_compatible31
end
end RectangularH3.FortyEight
