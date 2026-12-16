import ReverseCharge56
import FoldRestriction52

/-! Differentiation with each owner's own output correction allowed.
The large chart need not be an individual maximal kernel word. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial Matrix
noncomputable section
variable {a b r k c n : ℕ}
open scoped Classical

theorem frozen_chart57
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => radialSpan28 x ≤ LinearMap.ker (sectionMap28 x F)))
    (z : TripleMarks28 r a b c → ℂ)
    (hm : LocalMax34 F z) (x : PairVel38 r a b) :
    let S := LinearMap.ker (sectionMap28 z F)
    ∃ D : Pair31 a b →ₗ[ℂ] (Pair31 a b ⧸ S),
      (∀ j, D (Radial25 (z ∘ Sum.inl) j) = S.mkQ (arm38 z j (x j))) ∧
      ∀ i, x i = 0 → ∀ v ∈ LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ S,
        D v ∈ (LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map S.mkQ := by
  intro S
  let g := S.liftQ (sectionMap28 z F) le_rfl
  have hg : LinearMap.ker g = ⊥ := Submodule.ker_liftQ_eq_bot' S (sectionMap28 z F) rfl
  have hi (v : Pair31 a b) : g.leftInverse (sectionMap28 z F v) = S.mkQ v :=
    LinearMap.leftInverse_apply_of_inj hg (S.mkQ v)
  have hR (i) : sectionEq28 F (radPoly31 a b c i) := by
    apply section_generic28
    apply hF.mono
    intro y hy
    rw [rad_value31]
    exact hy (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨g.leftInverse.comp (derivMap38 z x F),?_,?_⟩
  · intro j
    rw [LinearMap.comp_apply,← rad_value31 z j,directional_eq38 z x _ _ (hR j),
      hi,radial_direction38]
  rintro i hx _ ⟨⟨⟨s,t⟩,rfl⟩,hv⟩
  let v := Sum.elim s t
  have h₀ : ((localEq30 F i).map (eval z)).mulVec v = 0 := by
    rw [local_equation30,← LinearMap.mem_ker]
    exact hv
  obtain ⟨w,hw,hker⟩ := section_at_max28 _ z (hm i) _ h₀
  have hw' : sectionEq28 F (localArm38 i w) := by
    apply section_generic28
    apply hker.mono
    intro y hy
    rw [local_value38,LinearMap.mem_ker]
    rw [local_equation30] at hy
    exact hy
  have hjet := directional_eq38 z x F _ hw'
  rw [local_value38,local_jet38,hw,hx,map_zero,add_zero] at hjet
  change g.leftInverse (derivMap38 z x F (arm38 z i v)) ∈ _
  rw [hjet,hi]
  exact ⟨_,in_tangent30 z i (packLocal30 r c (eval z ∘ deriv38 c x ∘ w)),rfl⟩

structure Test57 (a b r k n : ℕ) where
  owner : Fin k ↪ Fin r
  direction : Fin k → Fin n → (Fin a → ℂ) × (Fin b → ℂ)

namespace Test57
variable (D : Test57 a b r k n)
abbrev Wire := (Fin r) ⊕ (Fin k × Fin n)
abbrev radial (z : Marks25 r a b → ℂ) := Submodule.span ℂ (Set.range (Radial25 z))
abbrev tang (z : Marks25 r a b → ℂ) (l : Fin r) := LinearMap.range (pairMap28 z l)
def sample (z : Marks25 r a b → ℂ) (i : Fin k) (j : Fin n) :=
  pairMap28 z (D.owner i) (D.direction i j)
def input (z : Marks25 r a b → ℂ) : Wire (r:=r) (k:=k) (n:=n) → Pair31 a b :=
  Sum.elim (Radial25 z) (fun p => D.sample z p.1 p.2)
def openArm : Wire (r:=r) (k:=k) (n:=n) → Option (Fin r) :=
  Sum.elim (fun l => if l ∈ Set.range D.owner then none else some l)
    (fun p => some (D.owner p.1))
def cost (z : Marks25 r a b → ℂ) (v : Wire (r:=r) (k:=k) (n:=n)) :=
  radial z ⊔ (D.openArm v).elim ⊥ (tang z)
def Control (z : Marks25 r a b → ℂ) : Prop :=
  ∀ X : Wire (r:=r) (k:=k) (n:=n) → Pair31 a b,
  ∃ T : Pair31 a b →ₗ[ℂ] Pair31 a b, ∀ i, T (D.input z i)-X i ∈ D.cost z i

theorem velocities (z : TripleMarks28 r a b c → ℂ) (S : Submodule ℂ (Pair31 a b))
    (hS : radialSpan28 z≤S) (T : Pair31 a b →ₗ[ℂ] Pair31 a b)
    (hT : ∀ l, T (Radial25 (z ∘ Sum.inl) l) ∈ D.cost (z ∘ Sum.inl) (.inl l)) :
    ∃ x : PairVel38 r a b,
      (∀ i, x (D.owner i)=0) ∧
      ∀ l, S.mkQ (T (Radial25 (z ∘ Sum.inl) l)) = S.mkQ (arm38 z l (x l)) := by
  have h (l : Fin r) : ∃ y : Fin a ⊕ Fin b → ℂ,
      (l ∈ Set.range D.owner → y=0) ∧
      S.mkQ (T (Radial25 (z ∘ Sum.inl) l)) = S.mkQ (arm38 z l y) := by
    have hl := hT l
    by_cases hi : l ∈ Set.range D.owner
    · simp only [cost,openArm,Sum.elim_inl,if_pos hi,Option.elim_none,sup_bot_eq] at hl
      refine ⟨0,fun _ => rfl,?_⟩
      rw [map_zero,map_zero]
      exact (Submodule.Quotient.mk_eq_zero S).mpr (hS hl)
    · simp only [cost,openArm,Sum.elim_inl,if_neg hi,Option.elim_some] at hl
      obtain ⟨v,hv,_,⟨⟨p,q⟩,rfl⟩,he⟩ := Submodule.mem_sup.mp hl
      have hz : S.mkQ v=0 := (Submodule.Quotient.mk_eq_zero S).mpr (hS hv)
      refine ⟨Sum.elim p q,fun h => False.elim (hi h),?_⟩
      change _ = S.mkQ (pairMap28 (z ∘ Sum.inl) l (p,q))
      rw [← he,map_add,hz,zero_add]
  choose x hx hx' using h
  exact ⟨x,fun i => hx _ (Set.mem_range_self i),hx'⟩

theorem motion (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => radialSpan28 x ≤ LinearMap.ker (sectionMap28 x F)))
    (z : TripleMarks28 r a b c → ℂ) (hm : LocalMax34 F z)
    (hr : radialSpan28 z≤LinearMap.ker (sectionMap28 z F))
    (hc : D.Control (z ∘ Sum.inl))
    (X : Fin k → Fin n → Pair31 a b) :
    let S := LinearMap.ker (sectionMap28 z F)
    ∃ G : Pair31 a b →ₗ[ℂ] (Pair31 a b ⧸ S),
      (∀ l, G (Radial25 (z ∘ Sum.inl) l)=0) ∧
      ∃ J : Pair31 a b →ₗ[ℂ] (Pair31 a b ⧸ S),
      (∀ i v, v ∈ tang (z ∘ Sum.inl) (D.owner i) ⊓ S →
        J v ∈ (tang (z ∘ Sum.inl) (D.owner i)).map S.mkQ) ∧
      ∀ i j, S.mkQ (X i j) - (G+J) (D.sample (z ∘ Sum.inl) i j) ∈
        (tang (z ∘ Sum.inl) (D.owner i)).map S.mkQ := by
  intro S
  obtain ⟨T,hT⟩ := hc (Sum.elim 0 (fun p => X p.1 p.2))
  obtain ⟨x,hx,hx'⟩ := D.velocities z S hr T (fun l => by
    simpa only [input,Sum.elim_inl,Pi.zero_apply,sub_zero] using hT (.inl l))
  obtain ⟨J,hJ,hJ'⟩ := frozen_chart57 F hF z hm x
  refine ⟨S.mkQ.comp T-J,?_,J,fun i v h => hJ' _ (hx i) v h,?_⟩
  · intro l
    rw [LinearMap.sub_apply,LinearMap.comp_apply,hJ,hx',sub_self]
  intro i j
  rw [sub_add_cancel,LinearMap.comp_apply,← map_sub]
  have hv := hT (.inr (i,j))
  change T (D.sample _ i j)-X i j ∈ radial (z ∘ Sum.inl) ⊔ tang _ (D.owner i) at hv
  obtain ⟨v,hv,q,hq,he⟩ := Submodule.mem_sup.mp hv
  have hz : S.mkQ v=0 := (Submodule.Quotient.mk_eq_zero S).mpr (hr hv)
  refine ⟨-q,Submodule.neg_mem _ hq,?_⟩
  rw [← neg_sub,← he,map_neg,map_neg,map_add,hz,zero_add]

#print axioms velocities
#print axioms motion
end Test57
end
end RectangularH3.FortyEight

/-! Accounting by the *coefficient* kernel of each test. No linear
independence across owners, or even of the chosen sample vectors inside
one owner, is postulated. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b r k c n H M w g : ℕ}
namespace Test57
variable (D : Test57 a b r k n)

def synth (z : Marks25 r a b → ℂ) (i : Fin k) :
    (Fin n → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun x := ∑ j, x j • D.sample z i j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,mul_smul]

theorem synth_in (z : Marks25 r a b → ℂ) (i : Fin k) (x : Fin n → ℂ) :
    D.synth z i x ∈ tang z (D.owner i) := by
  change (∑ j, x j • D.sample z i j) ∈ tang z (D.owner i)
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ (x j) (LinearMap.mem_range_self (pairMap28 z (D.owner i)) (D.direction i j))

theorem choose_coeff (z : Marks25 r a b → ℂ) (i : Fin k) (S : Submodule ℂ (Pair31 a b))
    (hw : finrank ℂ ((tang z (D.owner i)).map S.mkQ)=w)
    (hn : M+w=n) :
    ∃ f : Fin M → Fin n → ℂ, LinearIndependent ℂ f ∧ ∀ j, D.synth z i (f j) ∈ S := by
  let A := S.mkQ.comp (D.synth z i)
  have h₀ : LinearMap.range A ≤ (tang z (D.owner i)).map S.mkQ := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,D.synth_in z i x,rfl⟩
  have h₁ := Submodule.finrank_mono h₀
  have h₂ := A.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h₂
  have h₃ : M≤finrank ℂ (LinearMap.ker A) := by omega
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h₃
  refine ⟨(LinearMap.ker A).subtype ∘ f,
    hf.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),?_⟩
  exact fun j => (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp (f j).property)

theorem actual (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => radialSpan28 x ≤ LinearMap.ker (sectionMap28 x F)))
    (z : TripleMarks28 r a b c → ℂ) (hm : LocalMax34 F z)
    (hr : radialSpan28 z≤LinearMap.ker (sectionMap28 z F))
    (hc : D.Control (z ∘ Sum.inl))
    (f : Fin k → Fin M → Fin n → ℂ) (hf : ∀ i, LinearIndependent ℂ (f i))
    (hy : ∀ i j, D.synth (z ∘ Sum.inl) i (f i j) ∈ LinearMap.ker (sectionMap28 z F)) :
    let S := LinearMap.ker (sectionMap28 z F)
    ∀ W : Fin k → Fin M → Pair31 a b ⧸ S, ∃ G : Pair31 a b →ₗ[ℂ] (Pair31 a b ⧸ S),
      (∀ l, G (Radial25 (z ∘ Sum.inl) l)=0) ∧
      ∀ i j, W i j-G (D.synth (z ∘ Sum.inl) i (f i j)) ∈
        (tang (z ∘ Sum.inl) (D.owner i)).map S.mkQ := by
  intro S W
  choose W' hW' using fun i j => Submodule.mkQ_surjective S (W i j)
  choose A hA using fun i => Layout52.independent_extension52 (f i) (hf i) (W' i)
  obtain ⟨G,hG,J,hJ,hc'⟩ := D.motion F hF z hm hr hc
    (fun i l => A i (Pi.single l 1))
  refine ⟨G,hG,?_⟩
  intro i j
  let P := (tang (z ∘ Sum.inl) (D.owner i)).map S.mkQ
  have h₀ (x : Fin n → ℂ) :
      S.mkQ (A i x)-(G+J) (D.synth (z ∘ Sum.inl) i x) ∈ P := by
    have hs : ∑ l, x l • (Pi.single l (1:ℂ) : Fin n → ℂ)=x := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have h := P.sum_mem (t:=Finset.univ) (fun l _ => P.smul_mem (x l) (hc' i l))
    simp only [smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,hs] at h
    exact h
  have h₁ := h₀ (f i j)
  rw [hA,hW',LinearMap.add_apply] at h₁
  have h₂ := P.add_mem h₁ (hJ i _ ⟨D.synth_in _ _ _,hy i j⟩)
  rw [← sub_sub,sub_add_cancel] at h₂
  exact h₂

theorem bill (hs : Strict a b c) (D : Test57 a b (expected a b c) k (L a b))
    (hd : Deep56 a b c H M w g) (hc : Contact.Generic D.Control) :
    k*M*g ≤ H*(g+w) := by
  obtain ⟨F,hF⟩ := hd.chart
  have hr := (expected_pos_lt_product hs).2.le
  obtain ⟨z,⟨⟨hz,hm⟩,hi⟩,ht⟩ :=
    (((hF.and (local_max34 F)).and (lift_open28 (radial_independent28 hr))).and
      (lift_open28 hc)).nonempty
  let S := LinearMap.ker (sectionMap28 z F)
  let A (i : Fin k) := (tang (z ∘ Sum.inl) (D.owner i)).map S.mkQ
  have h₀ : finrank ℂ S = expected a b c+H := hz.2.1
  have h₁ : finrank ℂ (Pair31 a b) = a*b := by
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  have h₂ : finrank ℂ (Pair31 a b ⧸ S) = g+w := by
    have h : finrank ℂ (Pair31 a b ⧸ S) + finrank ℂ S = finrank ℂ (Pair31 a b) :=
      Submodule.finrank_quotient_add_finrank S
    have hw := hd.dim
    unfold deficit at hw
    omega
  have hA (i : Fin k) : finrank ℂ ((Pair31 a b ⧸ S) ⧸ A i) = g := by
    have h : finrank ℂ ((Pair31 a b ⧸ S) ⧸ A i) + finrank ℂ (A i) = finrank ℂ (Pair31 a b ⧸ S) :=
      Submodule.finrank_quotient_add_finrank (A i)
    have hw : finrank ℂ (A i)=w := hz.2.2 (D.owner i)
    omega
  choose f hf hy using fun i => D.choose_coeff _ i S (hz.2.2 (D.owner i)) hd.depth
  have hres := fold_dimension52 S h₀ (ℓ:=0) (by rw [Fintype.card_fin,Nat.add_zero]) _ hi
    (fun l => hz.1 (Submodule.subset_span (Set.mem_range_self l)))
    _ hy A hA (D.actual F (hF.mono (fun _ h => h.1)) z hm hz.1 ht f hf hy)
  rwa [h₂,Nat.add_zero] at hres

#print axioms choose_coeff
#print axioms actual
#print axioms bill
end Test57
end
end RectangularH3.FortyEight
