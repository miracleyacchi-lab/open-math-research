import DirectedHessian38
import SharedRecord40
import ActualHessian38

/-! Deterministic mixed-product rank. Project away the opposite arm
of a chosen v-frame; this uses just v dimensions of the (m+v)-frame.
No positioning of the two projected spaces is required. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b v : ℕ}
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem choose_rank40 (f : U →ₗ[ℂ] W) (h : v ≤ finrank ℂ (LinearMap.range f)) :
    ∃ u : Fin v → U, LinearIndependent ℂ (f ∘ u) := by
  let Z := LinearMap.range f
  let B := Module.finBasis ℂ Z
  let e := Fin.castLEEmb h
  choose u hu using fun i : Fin v => LinearMap.mem_range.mp (B (e i)).property
  refine ⟨u,?_⟩
  change LinearIndependent ℂ (fun i => f (u i))
  simp_rw [hu]
  exact (B.linearIndependent.map' Z.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp e e.injective

theorem rank_mod40 (f : U →ₗ[ℂ] W) (Q : Submodule ℂ W) :
    finrank ℂ (LinearMap.range f) ≤ finrank ℂ (LinearMap.range (Q.mkQ.comp f))+finrank ℂ Q := by
  let P := LinearMap.range f
  let F := Q.mkQ.comp P.subtype
  have h₁ : finrank ℂ (LinearMap.ker F) ≤ finrank ℂ Q := by
    let G : LinearMap.ker F →ₗ[ℂ] Q := (P.subtype.comp (LinearMap.ker F).subtype).codRestrict Q
      (fun x => (Submodule.Quotient.mk_eq_zero _).mp x.property)
    have hi : Function.Injective G := by
      intro u v h
      have hh : (G u).val = (G v).val := congrArg (fun q : Q => q.val) h
      exact Subtype.ext (Subtype.ext hh)
    exact LinearMap.finrank_le_finrank_of_injective hi
  have h₂ : LinearMap.range F ≤ LinearMap.range (Q.mkQ.comp f) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y,congrArg Q.mkQ hy⟩
  exact F.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add (Submodule.finrank_mono h₂) h₁)

theorem product_independent40 {m : ℕ} (x : Fin m → Fin a → ℂ) (s : Fin v → Fin a → ℂ)
    (y : Fin m → Fin b → ℂ) (t : Fin v → Fin b → ℂ)
    (Q : Submodule ℂ (Fin a → ℂ))
    (hx : LinearIndependent ℂ (Q.mkQ ∘ x)) (ht : LinearIndependent ℂ t)
    (hs : ∀ i, s i ∈ Q) :
    LinearIndependent ℂ (fun p : Fin m × Fin v =>
      ((fun l k => t p.2 l * x p.1 k + y p.1 l * s p.2 k) : Pair31 a b)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨i,j⟩
  rw [Fintype.sum_prod_type] at hc
  apply Fintype.linearIndependent_iff.mp ht (fun z => c (i,z)) _ j
  funext l
  have h₀ : (∑ i, ∑ j, c (i,j) • (t j l • x i + y i l • s j)) = 0 := by
    have h := congrFun hc l
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h
    exact h
  have h₁ (z) : Q.mkQ (s z)=0 := (Submodule.Quotient.mk_eq_zero _).mpr (hs z)
  have h₂ := congrArg Q.mkQ h₀
  simp only [map_sum,map_smul,map_add,h₁,smul_zero,add_zero,map_zero] at h₂
  have h₃ : ∑ k, (∑ z, c (k,z)*t z l) • (Q.mkQ ∘ x) k = 0 := by
    simp only [Finset.sum_smul,mul_smul,Function.comp_apply]
    exact h₂
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact Fintype.linearIndependent_iff.mp hx (fun k => ∑ z, c (k,z)*t z l) h₃ i

theorem product_rank40 {m : ℕ} (A : U →ₗ[ℂ] (Fin a → ℂ)) (B : U →ₗ[ℂ] (Fin b → ℂ))
    (C : V →ₗ[ℂ] (Fin a → ℂ)) (D : V →ₗ[ℂ] (Fin b → ℂ))
    (hA : m+v ≤ finrank ℂ (LinearMap.range A))
    (hD : v ≤ finrank ℂ (LinearMap.range D))
    (S : Submodule ℂ (Pair31 a b))
    (h : ∀ u y, (fun l k => D y l*A u k + B u l*C y k) ∈ S) :
    m*v ≤ finrank ℂ S := by
  obtain ⟨y,hy⟩ := choose_rank40 D hD
  let Q := Submodule.span ℂ (Set.range (C ∘ y))
  have hQ : finrank ℂ Q ≤ v := by
    exact le_trans (finrank_range_le_card (R:=ℂ) (C ∘ y)) (Fintype.card_fin _).le
  have h₁ := rank_mod40 A Q
  obtain ⟨x,hx⟩ := choose_rank40 (Q.mkQ.comp A) (show m ≤ _ by omega)
  have hi := product_independent40 (A ∘ x) (C ∘ y) (B ∘ x) (D ∘ y)
    Q hx hy (fun j => Submodule.subset_span (Set.mem_range_self j))
  have hs : Submodule.span ℂ (Set.range (fun p : Fin m × Fin v =>
      ((fun l k => D (y p.2) l*A (x p.1) k + B (x p.1) l*C (y p.2) k) : Pair31 a b))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact h _ _
  have h₂ := Submodule.finrank_mono hs
  have h₃ := finrank_span_eq_card hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₃
  exact h₃.ge.trans h₂

#print axioms choose_rank40
#print axioms rank_mod40
#print axioms product_independent40
#print axioms product_rank40
end
end RectangularH3.FortyEight

/-! Extract ordinary polynomial frames of the support and equations
of the raised target S+T. Both come from the same rectangular chart,
with no independent generic-position premise on S. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r n : ℕ} {σ I : Type} [Fintype I]

def frameSpace40 (X : Frame40 n a b σ) (z : σ → ℂ) :=
  Submodule.span ℂ (Set.range (value40 z X))

theorem frame_chart40 (B : Matrix I (Fin a ⊕ Fin b) (MvPolynomial σ ℂ)) :
    ∃ X : Frame40 (a+b) a b σ, Contact.Generic (fun z =>
      frameSpace40 X z = LinearMap.ker (B.map (eval z)).mulVecLin) := by
  classical
  obtain ⟨J,_,hJ⟩ := polynomial_charts28 B
  let f : Fin (a+b) ≃ Fin a ⊕ Fin b :=
    Fintype.equivOfCardEq (by simp)
  let X : Frame40 (a+b) a b σ := fun j i => J i (f j)
  refine ⟨X,hJ.mono ?_⟩
  intro z hz
  have he : value40 z X = (J.map (eval z)).col ∘ f := rfl
  rw [frameSpace40,he,Set.range_comp,f.surjective.range_eq,Set.image_univ,
    ← Matrix.range_mulVecLin,hz.1]

def raised40 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :=
  wordSpace31 u z ⊔ LinearMap.range (arm38 z i)

def composeEq40 (A : Matrix (Fin b × Fin a) (Fin b × Fin a)
    (MvPolynomial (TripleMarks28 r a b c) ℂ)) (F : Eqns30 r a b c) : Eqns30 r a b c :=
  fun l j k => ∑ t, A l t * F t j k

theorem compose_eval40 (A : Matrix (Fin b × Fin a) (Fin b × Fin a)
    (MvPolynomial (TripleMarks28 r a b c) ℂ)) (F : Eqns30 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (y : Pair31 a b) :
    sectionMap28 z (composeEq40 A F) y = (A.map (eval z)).mulVecLin (sectionMap28 z F y) := by
  funext l
  simp only [composeEq40,sectionMap28,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVecLin_apply,
    Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem raised_chart40 (u : KernelWord31 r a b c) (i : Fin r) :
    ∃ G : Eqns30 r a b c, Contact.Generic (fun z =>
      LinearMap.ker (sectionMap28 z G) = raised40 u z i) := by
  classical
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨_,A,hA⟩ := polynomial_charts28 (localEq30 F i)
  refine ⟨composeEq40 A F,(hF.and hA).mono ?_⟩
  rintro z ⟨hz,_,ha⟩
  ext y
  rw [LinearMap.mem_ker,compose_eval40,← LinearMap.mem_ker,ha,
    raised40,← hz,Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx⟩
    change ((localEq30 F i).map (eval z)).mulVec x = _ at hx
    rw [local_equation30] at hx
    refine ⟨y-arm38 z i x,LinearMap.mem_ker.mpr ?_,_,⟨x,rfl⟩,sub_add_cancel _ _⟩
    rw [map_sub,sub_eq_zero]
    exact hx.symm
  · rintro ⟨x,hx,_,⟨y,rfl⟩,rfl⟩
    refine ⟨y,?_⟩
    rw [map_add,LinearMap.mem_ker.mp hx,zero_add]
    exact local_equation30 F i z y

theorem support_chart40 (u : KernelWord31 r a b c) (i : Fin r) :
    ∃ X : Frame40 (a+b) a b (TripleMarks28 r a b c), Contact.Generic (fun z =>
      frameSpace40 X z = support38 u z i) := by
  obtain ⟨F,hF⟩ := word_equations31 u
  obtain ⟨X,hX⟩ := frame_chart40 (localEq30 F i)
  refine ⟨X,(hF.and hX).mono ?_⟩
  rintro z ⟨hz,hx⟩
  ext y
  rw [hx,LinearMap.mem_ker,support38,Submodule.mem_comap,← hz,LinearMap.mem_ker]
  exact iff_of_eq (congrArg (fun x => x=0) (local_equation30 F i z y))

#print axioms frame_chart40
#print axioms compose_eval40
#print axioms raised_chart40
#print axioms support_chart40
end
end RectangularH3.FortyEight
