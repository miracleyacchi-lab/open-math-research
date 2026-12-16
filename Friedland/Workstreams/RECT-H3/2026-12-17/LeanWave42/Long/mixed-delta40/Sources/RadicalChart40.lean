import ContactGeometry40
import SharedRecord40

/-! Polynomial chart of the entire radical of the restricted Hessian.
The second argument tests the full support, not only the one vector
appearing in the selected Jacobian relation. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r n : ℕ}

def radical40 (A : Submodule ℂ (Vec40 a b)) (S : Submodule ℂ (Pair31 a b)) :=
  A ⊓ ⨅ y : A, S.comap (hess38 y.val)

theorem mem_radical40 (A : Submodule ℂ (Vec40 a b)) (S : Submodule ℂ (Pair31 a b))
    (x : Vec40 a b) :
    x ∈ radical40 A S ↔ x ∈ A ∧ ∀ y ∈ A, hess38 x y ∈ S := by
  simp only [radical40,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap,Subtype.forall]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun y hy => (hess_sym38 y x) ▸ h y hy⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun y hy => (hess_sym38 x y) ▸ h y hy⟩

def hessEq40 (G : Eqns30 r a b c)
    (x : Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ) :
    Matrix (Fin b × Fin a) (Fin a ⊕ Fin b) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of fun l => Sum.elim (fun k => ∑ j, G l j k * x (.inr j))
    (fun j => ∑ k, G l j k * x (.inl k))

theorem hess_eval40 (G : Eqns30 r a b c)
    (x : Fin a ⊕ Fin b → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (z : TripleMarks28 r a b c → ℂ) (u : Vec40 a b) :
    ((hessEq40 G x).map (eval z)).mulVec u =
      sectionMap28 z G (hess38 u (eval z ∘ x)) := by
  funext l
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hessEq40,Matrix.map_apply,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,map_sum,map_mul,Finset.sum_mul,
    sectionMap28,hess38,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
    mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [mul_assoc]
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

def bothEq40 (F G : Eqns30 r a b c) (i : Fin r)
    (X : Frame40 n a b (TripleMarks28 r a b c)) :
    Matrix ((Fin b × Fin a) ⊕ (Fin n × Fin b × Fin a)) (Fin a ⊕ Fin b)
      (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of (Sum.elim (localEq30 F i) (fun t => hessEq40 G (X t.1) t.2))

theorem both_mem40 (F G : Eqns30 r a b c) (i : Fin r)
    (X : Frame40 n a b (TripleMarks28 r a b c)) (z : TripleMarks28 r a b c → ℂ)
    (u : Vec40 a b) :
    u ∈ LinearMap.ker ((bothEq40 F G i X).map (eval z)).mulVecLin ↔
    arm38 z i u ∈ LinearMap.ker (sectionMap28 z F) ∧
      ∀ j, hess38 u (value40 z X j) ∈ LinearMap.ker (sectionMap28 z G) := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← show ((localEq30 F i).map (eval z)).mulVec u =
    sectionMap28 z F (arm38 z i u) from local_equation30 F i z u]
  constructor
  · intro h
    refine ⟨funext fun j => congrFun h (.inl j),fun j => LinearMap.mem_ker.mpr ?_⟩
    change sectionMap28 z G (hess38 u (eval z ∘ X j)) = 0
    rw [← hess_eval40]
    exact funext fun l => congrFun h (.inr (j,l))
  · rintro ⟨h,h'⟩
    funext t
    rcases t with t|⟨j,l⟩
    · exact congrFun h t
    · have he := LinearMap.mem_ker.mp (h' j)
      change sectionMap28 z G (hess38 u (eval z ∘ X j)) = 0 at he
      rw [← hess_eval40] at he
      exact congrFun he l

theorem radical_chart40 (u : KernelWord31 r a b c) (i : Fin r) :
    ∃ Y : Frame40 (a+b) a b (TripleMarks28 r a b c), Contact.Generic (fun z =>
      frameSpace40 Y z = radical40 (support38 u z i) (raised40 u z i)) := by
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨G,hG⟩ := raised_chart40 u i
  obtain ⟨X,hX⟩ := support_chart40 u i
  obtain ⟨Y,hY⟩ := frame_chart40 (bothEq40 F G i X)
  refine ⟨Y,(((hY.and hF).and hG).and hX).mono ?_⟩
  rintro z ⟨⟨⟨hy,hf⟩,hg⟩,hx⟩
  ext v
  rw [hy,both_mem40,hf,hg,mem_radical40]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    have hle : frameSpace40 X z ≤ (raised40 u z i).comap (hess38 v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h' j
    exact fun y hy' => hle (by rwa [hx])
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j => h' _ (by rw [← hx];exact Submodule.subset_span (Set.mem_range_self j))⟩

#print axioms mem_radical40
#print axioms hess_eval40
#print axioms both_mem40
#print axioms radical_chart40
end
end RectangularH3.FortyEight

/-! The mixed record is canonical although the chosen frames are
not. This removes the symmetry premise in the product ceiling for
the actual support and radical. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r m n N : ℕ}

def hessSpan40 (A B : Submodule ℂ (Vec40 a b)) :=
  Submodule.span ℂ (Set.range (fun t : A × B => hess38 t.2.val t.1.val))

theorem hess_mem40 (A B : Submodule ℂ (Vec40 a b))
    {x y : Vec40 a b} (hx : x∈A) (hy : y∈B) :
    hess38 y x ∈ hessSpan40 A B :=
  Submodule.subset_span ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

theorem cross_span40 (X : Frame40 n a b (TripleMarks28 r a b c))
    (Y : Frame40 m a b (TripleMarks28 r a b c)) (z : TripleMarks28 r a b c → ℂ) :
    recordSpan40 (cross40 X Y) z = hessSpan40 (frameSpace40 X z) (frameSpace40 Y z) := by
  let W := recordSpan40 (cross40 X Y) z
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
    change sectionValue28 z (cross40 X Y (finProdFinEquiv (i,j))) ∈
      hessSpan40 (frameSpace40 X z) (frameSpace40 Y z)
    rw [cross_value40]
    exact hess_mem40 _ _ (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  · have h₀ (j : Fin m) : frameSpace40 X z ≤ W.comap (hess38 (value40 z Y j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      rw [← cross_value40]
      exact Submodule.subset_span (Set.mem_range_self _)
    have h₁ (x : frameSpace40 X z) : frameSpace40 Y z ≤ W.comap (hess38 x.val) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply Submodule.mem_comap.mpr
      rw [hess_sym38]
      exact h₀ j x.property
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change hess38 y.val x.val ∈ W
    rw [hess_sym38]
    exact h₁ x y.property

def mixed40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  hessSpan40 (radical40 (support38 u z i) (raised40 u z i)) (support38 u z i)

theorem mixed_sub40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    mixed40 u z i ≤ raised40 u z i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change hess38 y.val x.val ∈ raised40 u z i
  rw [hess_sym38]
  exact ((mem_radical40 _ _ _).mp x.property).2 _ y.property

theorem mixed_move40 (u : KernelWord31 r a b c) (hu : WordSym31 u)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r) (τ : Equiv.Perm (Fin r)) :
    mixed40 u (z ∘ moveTriples28 a b c τ) i = mixed40 u z (τ i) := by
  have h₀ : (z ∘ moveTriples28 a b c τ) ∘ moveTriples28 a b c τ.symm = z := by
    funext t
    rcases t with ⟨j,k⟩|⟨j,k⟩ <;> simp [moveTriples28]
  have h₁ : wordSpace31 u (z ∘ moveTriples28 a b c τ) = wordSpace31 u z := by
    apply le_antisymm (word_stable31 u hu _ _)
    have h := word_stable31 u hu (z ∘ moveTriples28 a b c τ) τ.symm
    rwa [h₀] at h
  have h₂ : arm38 (z ∘ moveTriples28 a b c τ) i = arm38 z (τ i) := rfl
  simp only [mixed40,raised40,support38,h₁,h₂]

theorem stable_mixed40 (u : KernelWord31 r a b c) (hu : WordSym31 u)
    (out : Fin N ↪ Fin r) (i : Fin r) (hi : i ∉ Set.range out)
    (Z : Fin n → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (hz : Contact.Generic (fun z => recordSpan40 Z z = mixed40 u z i)) :
    StableRecord40 out Z := by
  intro τ hτ
  apply ((OneSided.generic_reindex (moveTriples28 a b c τ) _ hz).and hz).mono
  rintro z ⟨h₁,h₂⟩
  rw [h₁,h₂,mixed_move40 u hu,hτ i hi]

#print axioms cross_span40
#print axioms mixed_sub40
#print axioms mixed_move40
#print axioms stable_mixed40
end
end RectangularH3.FortyEight
