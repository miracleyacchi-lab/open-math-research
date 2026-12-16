import PolarRank38
import ActualHessian38
import HessianAggregate38

/-! Apply the polar rank inequality to the lifted actual tangent
Hessian, taking a genuine nonzero annihilator of its target. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r : ℕ}

abbrev Raw38 (a b : ℕ) := (Fin a ⊕ Fin b) → ℂ

def polar38 (P : Pair31 a b →ₗ[ℂ] ℂ) :
    Raw38 a b →ₗ[ℂ] Module.Dual ℂ (Raw38 a b) :=
  LinearMap.mk₂ ℂ (fun x y : Raw38 a b => P (hess38 y x))
    (fun x y v => map_add (P.comp (hess38 v)) x y)
    (fun t x v => map_smul (P.comp (hess38 v)) t x)
    (by
      intro v x y
      rw [hess_sym38 _ v,hess_sym38 x v,hess_sym38 y v]
      exact map_add (P.comp (hess38 v)) x y)
    (by
      intro t v x
      rw [hess_sym38 _ v,hess_sym38 x v]
      exact map_smul (P.comp (hess38 v)) t x)

theorem polar_array38 (P : Pair31 a b →ₗ[ℂ] ℂ) :
    2*rdim38 (array38 P) ≤ finrank ℂ (LinearMap.range (polar38 P)) := by
  let v : Fin a → Raw38 a b := fun i => Sum.elim (fun k => if i=k then 1 else 0) 0
  let w : Fin b → Raw38 a b := fun j => Sum.elim 0 (fun l => if j=l then 1 else 0)
  have h (i j) : hess38 (w j) (v i) = unit38 i j := by
    funext l k
    simp [hess38,v,w,unit38,ite_mul]
  apply polar_cross38 _ v w
  · intro i j
    exact congrArg P (h i j)
  · intro i j
    exact congrArg P ((hess_sym38 _ _).trans (h i j))
  · intro j k
    have hw : hess38 (w k) (w j) = 0 := by funext l i;simp [hess38,w]
    exact (congrArg P hw).trans (map_zero P)

theorem polar_label38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (i : Fin r) (hz : PolarMark38 (z ∘ Sum.inl))
    (hroom : finrank ℂ (localSpace38 u z i) < finrank ℂ (PairQ31 z ⧸ wordSpanQ31 u z)) :
    ∃ t, t ≤ a ∧ r < t*b+(a-t)*t ∧
      2*t+finrank ℂ (support38 u z i)+finrank ℂ (LinearMap.ker (localHessian38 u z i)) ≤ 2*(a+b) := by
  have h₀ : finrank ℂ (localTarget38 u z i) + finrank ℂ (localSpace38 u z i) =
      finrank ℂ (PairQ31 z ⧸ wordSpanQ31 u z) :=
    Submodule.finrank_quotient_add_finrank (localSpace38 u z i)
  have h₁ : 0 < finrank ℂ (localTarget38 u z i) := by
    by_contra! hn
    rw [show finrank ℂ (localTarget38 u z i)=0 by omega,zero_add] at h₀
    exact (ne_of_lt hroom) h₀
  have h₂ : 0 < finrank ℂ (Module.Dual ℂ (localTarget38 u z i)) := by
    rw [Subspace.dual_finrank_eq];exact h₁
  obtain ⟨g,hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h₂
  let Q := hessProjection38 u z i
  let P := g.comp Q
  have hp : P ≠ 0 := by
    intro h
    apply hg
    apply LinearMap.ext
    intro y
    have hq : Function.Surjective Q := (Submodule.mkQ_surjective _).comp
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _))
    obtain ⟨x,rfl⟩ := hq y
    exact LinearMap.congr_fun h x
  have he (k) : P (Radial25 (z ∘ Sum.inl) k) = 0 := by
    have hq : (radialSpan28 z).mkQ (Radial25 (z ∘ Sum.inl) k) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self k))
    simp only [P,Q,hessProjection38,LinearMap.comp_apply,hq,map_zero]
  refine ⟨rdim38 (array38 P),?_,array_cost38 P hp (z ∘ Sum.inl) hz he,?_⟩
  · unfold rdim38
    exact le_trans (finrank_range_le_card _) (Fintype.card_fin _).le
  have hker (x : LinearMap.ker (localHessian38 u z i)) (y : support38 u z i) :
      polar38 P x.val.val y.val = 0 := by
    have hh : Q (hess38 y.val x.val.val) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y
    exact (congrArg g hh).trans (map_zero _)
  have h₃ := polar_restrict38 (polar38 P) _ _ hker
  rw [show finrank ℂ (Raw38 a b) = a+b by
    unfold Raw38;rw [finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]] at h₃
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (polar_array38 P) _) _) h₃

#print axioms polar_array38
#print axioms polar_label38
end
end RectangularH3.FortyEight

/-! A genuine extra scalar cut at every admissible long-axis failure.
It combines incidence on the marked pair product and the actual
differentiated Jacobian budget, without a contact size or slope cut. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r t d E H M w δ T : ℕ}

theorem polar_arithmetic38 (h : r*(T+c)+c*H+δ < (r+E)*c+(r*M+H*w))
    (hw : M+w=T) (hH : H < r) (he : H<E)
    (hδ : (r-H)*d ≤ δ) (ht : 2*t ≤ 2*w+d) :
    2*t*(r-H) < c*(E-H)+w*(r-H) ∧ t*(r-H)<c*(E-H) := by
  have hr₀ := congrArg (fun x : ℕ => r*x) hw
  have hr₁ := congrArg (fun x : ℕ => w*x) (Nat.sub_add_cancel hH.le)
  have hr₂ := congrArg (fun x : ℕ => c*x) (Nat.sub_add_cancel he.le)
  have hcost : w*(r-H)+δ < c*(E-H) := by linarith only [h,hr₀,hr₁,hr₂]
  have hstar := Nat.mul_le_mul_right (r-H) ht
  constructor
  · linarith only [hcost,hδ,hstar]
  · linarith only [hcost,hδ,hstar,Nat.zero_le δ]

theorem least_rank38 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) (hp : 0<I.card) :
    ∃ i : ↥I, I.card*finrank ℂ (LinearMap.range (localHessian38 u z i.val)) ≤
      outsideRank38 u z I := by
  classical
  have h₀ : Nonempty (↥I) := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe];exact hp)
  let f := fun i : ↥I => finrank ℂ (LinearMap.range (localHessian38 u z i.val))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hi j hj)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at h
  exact ⟨i,h⟩

def PolarWindow38 (a b c H M : ℕ) : Prop :=
  let r := expected a b c
  let E := deficit a b c
  let w := L a b-M
  ∃ t, t ≤ a ∧ (a-t)*(b-t) < E ∧
    2*t*(r-H) < c*(E-H)+w*(r-H) ∧ t*(r-H) < c*(E-H)

theorem polar_charge38 (hs : Strict a b c) (hf : ¬ SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M) :
    PolarWindow38 a b c H M := by
  classical
  let r := expected a b c
  let w := L a b-M
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hm := h.1.2.2.2.2.1
  have hE := h.1.2.1
  have hH : H < r := by have := h.2.1;unfold r;omega
  have hR : r + deficit a b c = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  obtain ⟨u,_,_,_,hg⟩ := true_rank_charge38 hs hf hv
  have h₀ := lift_open28 (c:=c) (radial_independent28 (expected_pos_lt_product hs).2.le)
  obtain ⟨z,⟨⟨hz,_,hzq,I,hi,hcharge⟩,hzr⟩,hzp⟩ :=
    ((hg.and h₀).and (lift_open28 polar_marks38)).nonempty
  obtain ⟨i,hmin⟩ := least_rank38 u z I (by rw [hi];exact Nat.sub_pos_of_lt hH)
  rw [hi] at hmin
  have hlocal : finrank ℂ (localSpace38 u z i.val) = w :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hzq i.val)
  have hlt : finrank ℂ (localSpace38 u z i.val) < finrank ℂ (PairQ31 z ⧸ wordSpanQ31 u z) := by
    rw [hlocal,(pair_ranks34 u z hzr hz).2]
    have := h.2.2.1
    unfold w;omega
  obtain ⟨t,ht,ht',hts⟩ := polar_label38 u z i.val hzp hlt
  refine ⟨t,ht,?_,?_⟩
  · have h₁ := congrArg (fun x : ℕ => b*x) (Nat.sub_add_cancel ht)
    have h₂ := congrArg (fun x : ℕ => (a-t)*x) (Nat.sub_add_cancel (ht.trans hb))
    change r < _ at ht'
    linarith only [hR,ht',h₁,h₂]
  rw [← hR,show a+b+c-2=L a b+c by unfold L;omega] at hcharge
  apply polar_arithmetic38 hcharge (Nat.add_sub_of_le hm) hH hE hmin
  have hs₀ := support_dimension38 u z i.val hm ha (hzq i.val)
  have hs₁ := (localHessian38 u z i.val).finrank_range_add_finrank_ker
  unfold L at hm ⊢
  omega

theorem polar_failure38 (hs : Strict a b c) (hc : L a b ≤ c) (hf : ¬ SpanAt a b c) :
    ∃ H M, JointGenuine36 a b c H M ∧ SharpWindow33 a b c H M ∧
      PolarWindow38 a b c H M := by
  obtain ⟨H,M,hv,h⟩ := charged_sharp36 hs hc hf
  exact ⟨H,M,hv,h,polar_charge38 hs hf hv h⟩

#print axioms polar_arithmetic38
#print axioms least_rank38
#print axioms polar_charge38
#print axioms polar_failure38
end
end RectangularH3.FortyEight
