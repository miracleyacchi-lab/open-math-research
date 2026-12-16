import FlagJets34

/-! All contact-label velocities at once. Pointwise Hessians on every
selected label are the restrictions of *one* movement of the word.
No assertion that every contact vector comes from the Jacobian kernel. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r : ℕ}
abbrev PairVel38 (r a b : ℕ) := Fin r → Fin a ⊕ Fin b → ℂ

def arm38 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    (Fin a ⊕ Fin b → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun v := component28 z i (packLocal30 r c v)
  map_add' v w := by
    change pairMap28 (z ∘ Sum.inl) i ((v+w) ∘ Sum.inl,(v+w) ∘ Sum.inr) =
      pairMap28 (z ∘ Sum.inl) i (v ∘ Sum.inl,v ∘ Sum.inr) +
      pairMap28 (z ∘ Sum.inl) i (w ∘ Sum.inl,w ∘ Sum.inr)
    exact map_add (pairMap28 (z ∘ Sum.inl) i) (v ∘ Sum.inl,v ∘ Sum.inr) (w ∘ Sum.inl,w ∘ Sum.inr)
  map_smul' t v := by
    exact map_smul (pairMap28 (z ∘ Sum.inl) i) t (v ∘ Sum.inl,v ∘ Sum.inr)

/-- v is the fixed second argument. -/
def hess38 (v : Fin a ⊕ Fin b → ℂ) :
    (Fin a ⊕ Fin b → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun x j k := x (.inr j) * v (.inl k) + v (.inr j) * x (.inl k)
  map_add' x y := by funext j k;simp [add_mul,mul_add];ring
  map_smul' t x := by funext j k;simp;ring

def deriv38 (c : ℕ) (x : PairVel38 r a b) :
    Derivation ℂ (MvPolynomial (TripleMarks28 r a b c) ℂ)
      (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  mkDerivation ℂ (fun t => C (t.elim (fun p => x p.1 p.2) 0))

theorem deriv_mul38 (x : PairVel38 r a b) (p q : MvPolynomial (TripleMarks28 r a b c) ℂ) :
    deriv38 c x (p*q) = deriv38 c x p * q + p * deriv38 c x q := by
  simp only [(deriv38 c x).leibniz p q,smul_eq_mul,mul_comm,add_comm]

theorem deriv_X38 (x : PairVel38 r a b) (i : Fin r) (j : Fin a ⊕ Fin b) :
    deriv38 c x (X (.inl (i,j))) = C (x i j) := by rw [deriv38,mkDerivation_X];rfl

def derivMap38 (z : TripleMarks28 r a b c → ℂ) (x : PairVel38 r a b) (F : Eqns30 r a b c) :=
  -sectionMap28 z (fun i j k => deriv38 c x (F i j k))

def derivJet38 (z : TripleMarks28 r a b c → ℂ) (x : PairVel38 r a b)
    (Y : Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ) : Pair31 a b :=
  fun j k => eval z (deriv38 c x (Y j k))

theorem directional_eq38 (z : TripleMarks28 r a b c → ℂ) (x : PairVel38 r a b)
    (F : Eqns30 r a b c) (Y : Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (h : sectionEq28 F Y) :
    derivMap38 z x F (sectionValue28 z Y) = sectionMap28 z F (derivJet38 z x Y) := by
  funext i
  have e := congrArg (eval z) (congrArg (deriv38 c x) (h i))
  simp only [map_sum,deriv_mul38,map_add,map_mul,map_zero,Finset.sum_add_distrib] at e
  exact neg_eq_of_add_eq_zero_left (by rw [add_comm];exact e)

theorem radial_direction38 (z : TripleMarks28 r a b c → ℂ) (x : PairVel38 r a b) (i : Fin r) :
    derivJet38 z x (radPoly31 a b c i) = arm38 z i (x i) := by
  funext j k
  simp [derivJet38,radPoly31,deriv_X38,arm38,component28,packLocal30,pairMap28]
  ring

def localArm38 (i : Fin r)
    (w : Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  fun (j : Fin b) (k : Fin a) =>
    X (.inl (i,.inr j)) * w (.inl k) + w (.inr j) * X (.inl (i,.inl k))

theorem local_value38 (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (w : Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ) :
    sectionValue28 z (localArm38 i w) = arm38 z i (eval z ∘ w) := by
  funext j k
  simp [sectionValue28,localArm38,arm38,component28,packLocal30,pairMap28]

theorem local_jet38 (z : TripleMarks28 r a b c → ℂ) (x : PairVel38 r a b) (i : Fin r)
    (w : Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ) :
    derivJet38 z x (localArm38 i w) =
      arm38 z i (eval z ∘ deriv38 c x ∘ w) + hess38 (eval z ∘ w) (x i) := by
  funext j k
  simp [derivJet38,localArm38,deriv_X38,arm38,component28,packLocal30,pairMap28,hess38]
  ring

theorem hessian_motion38 (u : KernelWord31 r a b c)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (z : TripleMarks28 r a b c → ℂ) (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hm : LocalMax34 F z) (x : PairVel38 r a b)
    (hx : ∀ i, arm38 z i (x i) ∈ wordSpace31 u z) :
    let Q := (radialSpan28 z).mkQ
    let S := wordSpanQ31 u z
    ∃ D : PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ S), ∀ i v, arm38 z i v ∈ wordSpace31 u z →
      D (Q (arm38 z i v)) - S.mkQ (Q (hess38 v (x i))) ∈ (tangentQ31 z i).map S.mkQ := by
  intro Q S
  have hR (i) : sectionEq28 F (radPoly31 a b c i) := by
    apply section_generic28
    apply hF.mono
    intro y hy
    rw [hy,rad_value31]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  have hr : radialSpan28 z ≤ LinearMap.ker (derivMap38 z x F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← rad_value31 z i,directional_eq38 z x _ _ (hR i),radial_direction38,← LinearMap.mem_ker,hz]
    exact hx i
  obtain ⟨D,hD⟩ := word_descent31 _ _ _ _ hz.symm hr
  let D₀ : PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ S) := D
  refine ⟨D₀,?_⟩
  intro i v hv
  have h₀ : ((localEq30 F i).map (eval z)).mulVec v = 0 := by
    rw [local_equation30,← LinearMap.mem_ker,hz]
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
  rw [local_value38,local_jet38,hw] at hjet
  let t := arm38 z i (eval z ∘ deriv38 c x ∘ w)
  have hstep : D₀ (Q (arm38 z i v)) = S.mkQ (Q (t+hess38 v (x i))) := hD _ _ hjet
  rw [hstep,map_add,map_add,add_sub_cancel_right]
  exact ⟨Q t,⟨t,in_tangent30 z i (packLocal30 r c (eval z ∘ deriv38 c x ∘ w)),rfl⟩,rfl⟩

#print axioms hessian_motion38
end
end RectangularH3.FortyEight
