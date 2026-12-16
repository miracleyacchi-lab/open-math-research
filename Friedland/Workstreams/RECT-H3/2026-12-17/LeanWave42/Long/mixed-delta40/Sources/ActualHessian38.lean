import DirectedHessian38
import HessianBudget38

/-! Independent local Hessian ranks spend the actual top-layer
budget. No independent variation of the selected planes is assumed. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r : ℕ} {ι : Type} [Fintype ι]
variable (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)

def support38 (i : Fin r) := (wordSpace31 u z).comap (arm38 z i)
def localSpace38 (i : Fin r) := (tangentQ31 z i).map (wordSpanQ31 u z).mkQ
abbrev localTarget38 (i : Fin r) := (PairQ31 z ⧸ wordSpanQ31 u z) ⧸ localSpace38 u z i
abbrev localTest38 (i : Fin r) := support38 u z i →ₗ[ℂ] localTarget38 u z i

theorem hess_sym38 (x y : Fin a ⊕ Fin b → ℂ) : hess38 x y = hess38 y x := by
  funext j k
  exact add_comm _ _

def hessProjection38 (i : Fin r) :=
  (localSpace38 u z i).mkQ.comp ((wordSpanQ31 u z).mkQ.comp (radialSpan28 z).mkQ)

def localHessian38 (i : Fin r) : support38 u z i →ₗ[ℂ] localTest38 u z i :=
  let A := support38 u z i
  let p := hessProjection38 u z i
  LinearMap.mk₂ ℂ (fun (x y : A) => p (hess38 y.val x.val))
    (fun x y v => map_add ((p.comp (hess38 v.val)).comp A.subtype) x y)
    (fun t x v => map_smul ((p.comp (hess38 v.val)).comp A.subtype) t x)
    (by
      intro v x y
      rw [hess_sym38 _ v.val,hess_sym38 x.val v.val,hess_sym38 y.val v.val]
      exact map_add ((p.comp (hess38 v.val)).comp A.subtype) x y)
    (by
      intro t v x
      rw [hess_sym38 _ v.val,hess_sym38 x.val v.val]
      exact map_smul ((p.comp (hess38 v.val)).comp A.subtype) t x)

def jetRestriction38 (i : Fin r) :
    (PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ wordSpanQ31 u z)) →ₗ[ℂ] localTest38 u z i where
  toFun D := (localSpace38 u z i).mkQ.comp (D.comp
    ((radialSpan28 z).mkQ.comp ((arm38 z i).comp (support38 u z i).subtype)))
  map_add' D E := by
    apply LinearMap.ext
    intro x
    exact map_add (localSpace38 u z i).mkQ (D ((radialSpan28 z).mkQ (arm38 z i x.val))) (E ((radialSpan28 z).mkQ (arm38 z i x.val)))
  map_smul' t D := by
    apply LinearMap.ext
    intro x
    exact map_smul (localSpace38 u z i).mkQ t (D ((radialSpan28 z).mkQ (arm38 z i x.val)))

theorem jet_respects38 (D : PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ wordSpanQ31 u z))
    (h : respects34 (wordSpanQ31 u z) (tangentQ31 z) D) (i : Fin r) :
    jetRestriction38 u z i D = 0 := by
  apply LinearMap.ext
  intro v
  let y := arm38 z i v.val
  have hm : (radialSpan28 z).mkQ y ∈
      (tangentQ31 z i ⊓ wordSpanQ31 u z : Submodule ℂ (PairQ31 z)) :=
    ⟨⟨y,in_tangent30 z i (packLocal30 r c v.val),rfl⟩,⟨y,v.property,rfl⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (localSpace38 u z i)).mpr (h i _ hm)

set_option backward.isDefEq.respectTransparency false in
theorem outside_motion38 (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hm : LocalMax34 F z) (I : Finset (Fin r))
    (y : ∀ i : ↥I, LinearMap.range (localHessian38 u z i.val)) :
    ∃ D : PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ wordSpanQ31 u z),
      (∀ i : ↥I, jetRestriction38 u z i.val D = (y i).val) ∧
      ∀ j ∉ I, ∀ v ∈ wordPlane31 u z j, D v ∈ localSpace38 u z j := by
  classical
  choose ξ hξ using fun i : ↥I => LinearMap.mem_range.mp (y i).property
  let x : PairVel38 r a b := fun j => if hj : j ∈ I then (ξ ⟨j,hj⟩).val else 0
  have hx (j) : arm38 z j (x j) ∈ wordSpace31 u z := by
    by_cases hj : j ∈ I
    · rw [show x j = (ξ ⟨j,hj⟩).val by unfold x;rw [dif_pos hj]]
      exact (ξ ⟨j,hj⟩).property
    · rw [show x j = 0 by unfold x;rw [dif_neg hj],map_zero]
      exact Submodule.zero_mem _
  obtain ⟨D,hD⟩ := hessian_motion38 u F hF z hz hm x hx
  refine ⟨D,?_,?_⟩
  · intro i
    apply LinearMap.ext
    intro v
    have h := hD i.val v.val v.property
    rw [show x i.val = (ξ i).val by unfold x;rw [dif_pos i.property]] at h
    have he := (Submodule.Quotient.mk_eq_zero (localSpace38 u z i.val)).mpr h
    rw [Submodule.Quotient.mk_sub,sub_eq_zero] at he
    rw [← hξ i]
    exact he
  · intro j hj v hv
    obtain ⟨⟨_,⟨⟨a₀,b₀⟩,rfl⟩,he⟩,hs⟩ := hv
    let Q := radialSpan28 z
    have h : pairMap28 (z ∘ Sum.inl) j (a₀,b₀) ∈
        ((wordSpace31 u z).map Q.mkQ).comap Q.mkQ := by
      apply Submodule.mem_comap.mpr
      rw [he]
      exact hs
    rw [Submodule.comap_map_mkQ,sup_of_le_right
      (show Q ≤ wordSpace31 u z from le_sup_left)] at h
    have h' := hD j (Sum.elim a₀ b₀) h
    rw [show x j = 0 by unfold x;rw [dif_neg hj],map_zero,map_zero,map_zero,sub_zero] at h'
    rw [← he]
    exact h'

theorem outside_charge38 (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hm : LocalMax34 F z)
    (e : ι → Fin r) (he : Submodule.span ℂ (Set.range (wordY31 u z ∘ e)) = wordSpanQ31 u z)
    (I : Finset (Fin r)) (hI : ∀ j, e j ∉ I) :
    (∑ i : ↥I, finrank ℂ (LinearMap.range (localHessian38 u z i.val))) +
        finrank ℂ (layer34 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) ⊤) ≤
      (∑ i, finrank ℂ (wordPlane31 u z i)) + ∑ j, finrank ℂ (localSpace38 u z (e j)) := by
  let S := wordSpanQ31 u z
  have hY (i) : wordY31 u z i ∈ S := by
    unfold S wordSpanQ31
    rw [← word_span31]
    exact Submodule.subset_span (Set.mem_range_self i)
  let G := LinearMap.pi (fun i : ↥I => jetRestriction38 u z i.val)
  refine product_budget38 S (tangentQ31 z) (wordY31 u z) hY e he G
    (fun D hd => funext fun i => jet_respects38 u z D hd i.val)
    (fun i => LinearMap.range (localHessian38 u z i.val)) ?_
  intro y
  obtain ⟨D,hD,hd⟩ := outside_motion38 u z F hF hz hm I y
  exact ⟨D,hD,fun j => hd _ (hI j) _ ⟨⟨_,in_tangent30 z (e j) (eval z ∘ u),rfl⟩,hY (e j)⟩⟩

#print axioms jet_respects38
#print axioms outside_motion38
#print axioms outside_charge38
end
end RectangularH3.FortyEight
