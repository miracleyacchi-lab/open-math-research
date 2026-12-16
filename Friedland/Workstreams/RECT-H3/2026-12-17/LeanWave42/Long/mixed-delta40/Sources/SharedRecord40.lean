import RelationKernel28
import DirectedHessian38
import LiftSymmetry28
import OrbitKernel31

/-! One outside motion drives all entries of a bilinear record.
The full relation space uses its actual dimension, not the number
of columns; in particular the columns need not be independent. -/
namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {a b p N e : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U]
local notation "V" => (Fin b → Fin a → ℂ)

theorem relation_record40 (S : Submodule ℂ V) (X : Fin p → V) (R : Fin N → V)
    (hR : ∀ i, R i ∈ S) (hX : ∀ i, X i ∈ S)
    (hsize : e + finrank ℂ S ≤ N + finrank ℂ (Submodule.span ℂ (Set.range X))) :
    e ≤ finrank ℂ (fullRelations28 (K:=ℂ) ⊥ X R) := by
  let W := (⊥ : Submodule ℂ V) ⊔ Submodule.span ℂ (Set.range X)
  have hspan : W = Submodule.span ℂ (Set.range X) := by unfold W;rw [bot_sup_eq]
  have hW : W ≤ S := sup_le bot_le (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hX i))
  let F := W.mkQ.comp (Fintype.linearCombination ℂ R)
  have hf : LinearMap.range F ≤ S.map W.mkQ := by
    unfold F
    rw [LinearMap.range_comp,Fintype.range_linearCombination]
    apply Submodule.map_mono
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hR i)
  have hm := quotient_above28 S W hW
  have h := Submodule.finrank_mono hf
  have hr := F.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at hr
  change e ≤ finrank ℂ (LinearMap.ker F)
  rw [← hspan] at hsize
  omega

def RecordMotion40 (S : Submodule ℂ V) (X : Fin p → V) (R : Fin N → V)
    (x : Fin N → Fin a → ℂ) (A : U →ₗ[ℂ] (Fin p → V)) : Prop :=
  ∀ i j, ∃ (D : V →ₗ[ℂ] (V ⧸ S)) (u : U),
    (∀ k, D (R k) = if k=i then S.mkQ (Pi.single j (x i)) else 0) ∧
    ∀ l, D (X l) = S.mkQ (A u l)

theorem motion_incidence40 (S : Submodule ℂ V) (X : Fin p → V) (R : Fin N → V)
    (x : Fin N → Fin a → ℂ) (A : U →ₗ[ℂ] (Fin p → V))
    (hR : ∀ i, R i ∈ S) (hX : ∀ i, X i ∈ S)
    (hsize : e + finrank ℂ S ≤ N + finrank ℂ (Submodule.span ℂ (Set.range X)))
    (hm : RecordMotion40 S X R x A)
    (hu : ∀ s t : Fin e ↪ Fin N,
      finrank ℂ ((fullRelations28 (K:=ℂ) ⊥ X R).map (restrict28 s)) =
        finrank ℂ ((fullRelations28 (K:=ℂ) ⊥ X R).map (restrict28 t))) :
    e≤N ∧ ∃ C : Matrix (Fin N) (Fin e) ℂ, (∀ k, minorDet C k ≠ 0) ∧
      finrank ℂ (incidence S x C) ≤ finrank ℂ U := by
  have h := relation_record40 S X R hR hX hsize
  have he := h.trans (fullRelations28 (K:=ℂ) ⊥ X R).finrank_le
  rw [finrank_pi,Fintype.card_fin] at he
  obtain ⟨C,hc,hs⟩ := relation_spark28 _ h hu
  choose y hy using fun k => relation_equations28 (K:=ℂ) ⊥ X R (C.col k) (hc k)
  let f : U →ₗ[ℂ] (Fin e → (V ⧸ S)) :=
    LinearMap.pi fun k => ∑ l, (y k l) • (S.mkQ.comp ((LinearMap.proj l).comp A))
  refine ⟨he,C,hs,le_trans (Submodule.finrank_mono (show incidence S x C ≤ LinearMap.range f from ?_))
    (LinearMap.finrank_range_le f)⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  obtain ⟨D,u,hD,hA⟩ := hm i j
  refine ⟨u,?_⟩
  funext k
  have h₀ := hy k
  rw [Submodule.mem_bot,sub_eq_zero] at h₀
  have h₁ := congrArg D h₀
  simp only [map_sum,map_smul,hD,hA,smul_ite,smul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h₁
  simp only [f,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]
  exact h₁.symm

#print axioms relation_record40
#print axioms motion_incidence40
end
end RectangularH3.FortyEight

/-! Mixed Hessian products as a moving record. Their outside
derivatives use only the two input frames, counted once, rather than
one unknown per product. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r n m N : ℕ} {σ I : Type}

abbrev Vec40 (a b : ℕ) := Fin a ⊕ Fin b → ℂ
abbrev Frame40 (n a b : ℕ) (σ : Type) := Fin n → Fin a ⊕ Fin b → MvPolynomial σ ℂ
abbrev Cost40 (n m a b : ℕ) := (Fin n → Vec40 a b) × (Fin m → Vec40 a b)

def cross40 (X : Frame40 n a b σ) (Y : Frame40 m a b σ)
    (s : Fin (n*m)) (j : Fin b) (k : Fin a) :=
  let p := finProdFinEquiv.symm s
  X p.1 (.inr j) * Y p.2 (.inl k) + Y p.2 (.inr j) * X p.1 (.inl k)

def value40 (z : σ → ℂ) (X : Frame40 n a b σ) : Fin n → Vec40 a b :=
  fun i l => eval z (X i l)

def growth40 (z : σ → ℂ) (d : σ) (X : Frame40 n a b σ) : Fin n → Vec40 a b :=
  fun i l => eval z (pderiv d (X i l))

def record40 (X : Fin n → Vec40 a b) (Y : Fin m → Vec40 a b) :
    Cost40 n m a b →ₗ[ℂ] (Fin (n*m) → Pair31 a b) :=
  LinearMap.pi fun s =>
    let p := finProdFinEquiv.symm s
    (hess38 (Y p.2)).comp ((LinearMap.proj p.1).comp (LinearMap.fst ℂ _ _)) +
    (hess38 (X p.1)).comp ((LinearMap.proj p.2).comp (LinearMap.snd ℂ _ _))

theorem cost_dimension40 :
    finrank ℂ (Cost40 n m a b) = (n+m)*(a+b) := by
  simp [Cost40,Vec40,Module.finrank_prod,finrank_pi_fintype,Nat.add_mul]

theorem cross_value40 (X : Frame40 n a b σ) (Y : Frame40 m a b σ)
    (z : σ → ℂ) (i : Fin n) (j : Fin m) :
    sectionValue28 z (cross40 X Y (finProdFinEquiv (i,j))) =
      hess38 (value40 z Y j) (value40 z X i) := by
  funext l k
  simp [sectionValue28,cross40,hess38,value40]

theorem cross_jet40 (X : Frame40 n a b σ) (Y : Frame40 m a b σ)
    (z : σ → ℂ) (d : σ) (s : Fin (n*m)) :
    sectionJet28 z d (cross40 X Y s) =
      record40 (value40 z X) (value40 z Y) (growth40 z d X,growth40 z d Y) s := by
  funext l k
  simp [sectionJet28,cross40,record40,hess38,growth40,value40]
  ring

theorem radial_jet40 (z : TripleMarks28 r a b c → ℂ) (i t : Fin r) (j : Fin b) :
    sectionJet28 z (.inl (i,.inr j)) (radPoly31 a b c t) =
      if t = i then Pi.single j (fun k => z (.inl (i,.inl k))) else 0 := by
  funext l k
  by_cases h : t = i
  · subst t
    by_cases he : l = j
    · subst l
      simp [sectionJet28,radPoly31]
    · simp [sectionJet28,radPoly31,he]
  · simp [sectionJet28,radPoly31,h]

theorem bilinear_motion40 (out : Fin N ↪ Fin r)
    (X : Frame40 n a b (TripleMarks28 r a b c))
    (Y : Frame40 m a b (TripleMarks28 r a b c))
    (F : I → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (hR : ∀ i, sectionEq28 F (radPoly31 a b c i))
    (hX : ∀ l, sectionEq28 F (cross40 X Y l))
    (z : TripleMarks28 r a b c → ℂ) :
    RecordMotion40 (LinearMap.ker (sectionMap28 z F))
      (fun l => sectionValue28 z (cross40 X Y l))
      (fun i => Radial25 (z ∘ Sum.inl) (out i))
      (fun i k => z (.inl (out i,.inl k))) (record40 (value40 z X) (value40 z Y)) := by
  let S := LinearMap.ker (sectionMap28 z F)
  let g := S.liftQ (sectionMap28 z F) le_rfl
  have hg : LinearMap.ker g = ⊥ := Submodule.ker_liftQ_eq_bot' S (sectionMap28 z F) rfl
  have hi (v : Pair31 a b) : g.leftInverse (sectionMap28 z F v) = S.mkQ v :=
    LinearMap.leftInverse_apply_of_inj hg (S.mkQ v)
  intro i j
  let d : TripleMarks28 r a b c := .inl (out i,.inr j)
  refine ⟨g.leftInverse.comp (sectionDeriv28 z d F),
    (growth40 z d X,growth40 z d Y),?_,?_⟩
  · intro k
    simp only [LinearMap.comp_apply]
    rw [← rad_value31 z (out k),section_equations28 z d F _ (hR _),
      hi,show d = .inl (out i,.inr j) from rfl,radial_jet40]
    by_cases hk : k=i
    · subst k
      simp [S]
    · simp [out.injective.eq_iff,hk]
  · intro l
    simp only [LinearMap.comp_apply]
    rw [section_equations28 z d F _ (hX l),hi,cross_jet40]

#print axioms cost_dimension40
#print axioms cross_value40
#print axioms cross_jet40
#print axioms radial_jet40
#print axioms bilinear_motion40
end
end RectangularH3.FortyEight

/-! Uniform restriction ranks for the whole mixed record over
triples. No equivariance of a basis or individual product is used. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {r a b c p N e : ℕ}

def recordSpan40 (X : Fin p → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (z : TripleMarks28 r a b c → ℂ) :=
  Submodule.span ℂ (Set.range (fun l => sectionValue28 z (X l)))

def StableRecord40 (out : Fin N ↪ Fin r)
    (X : Fin p → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ) : Prop :=
  ∀ τ : Equiv.Perm (Fin r), (∀ i ∉ Set.range out, τ i = i) →
    Contact.Generic (fun z => recordSpan40 X (z ∘ moveTriples28 a b c τ) ≤ recordSpan40 X z)

theorem record_symmetry40 (out : Fin N ↪ Fin r)
    (X : Fin p → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (hs : StableRecord40 out X) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      let U := fullRelations28 (K:=ℂ) ⊥ (fun l => sectionValue28 z (X l))
        (fun i => Radial25 (z ∘ Sum.inl) (out i))
      ∀ s t : Fin e ↪ Fin N, finrank ℂ (U.map (restrict28 s)) =
        finrank ℂ (U.map (restrict28 t))) := by
  classical
  let R := fun i => radPoly31 a b c (out i)
  let Q : Fin 0 → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ := 0
  let A := augmented28 R X Q
  let f : Fin N ↪ (Fin N ⊕ Fin p ⊕ Fin 0) := ⟨Sum.inl,Sum.inl_injective⟩
  apply common_projection28 A f
  · refine ⟨1,one_ne_zero,?_⟩
    intro z _
    have he : Set.range (fun d => sectionValue28 z (Q d)) = ∅ := Set.range_eq_empty _
    unfold A f
    rw [augmented_relations28,he,Submodule.span_empty]
    unfold R
    simp_rw [rad_value31]
  · intro π
    let τ := Equiv.Perm.viaFintypeEmbedding π.symm out
    have hτ : ∀ i ∉ Set.range out, τ i = i :=
      fun _ hi => Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi
    refine ⟨moveTriples28 a b c τ,(hs τ hτ).mono ?_⟩
    intro z hx v hv
    let y := z ∘ moveTriples28 a b c τ
    let W : Submodule ℂ (Fin b → Fin a → ℂ) := ⊥ ⊔ recordSpan40 X z
    let V : Submodule ℂ (Fin b → Fin a → ℂ) := ⊥ ⊔ recordSpan40 X y
    have hle : V ≤ W := sup_le_sup le_rfl hx
    have he : (∑ i, v (π i) • Radial25 (z ∘ Sum.inl) (out i)) =
        ∑ i, v i • Radial25 (y ∘ Sum.inl) (out i) := by
      rw [← Equiv.sum_comp π (fun i => v i • Radial25 (y ∘ Sum.inl) (out i))]
      apply Finset.sum_congr rfl
      intro i _
      change v (π i) • Radial25 (z ∘ Sum.inl) (out i) =
          v (π i) • Radial25 (z ∘ Sum.inl) (τ (out (π i)))
      simp [τ]
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    change (∑ i, v (π i) • Radial25 (z ∘ Sum.inl) (out i)) ∈ W
    rw [he]
    exact hle ((Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hv))

#print axioms record_symmetry40
end
end RectangularH3.FortyEight
