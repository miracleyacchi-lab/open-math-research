import SharedRecord40
import PencilExit39
import RadicalChart40

/-! Universal product ceiling by moving a shared two-frame record
through the genuine outside marks. Dimension, polynomial membership
and permutation hypotheses are named explicitly here. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c e N n m K g v : ℕ} {I : Type}

theorem mixed_ceiling40
    (out : Fin N ↪ Fin (expected a b c)) (hgate : PencilGate39 a b c N e K)
    (X : Frame40 n a b (TripleMarks28 (expected a b c) a b c))
    (Y : Frame40 m a b (TripleMarks28 (expected a b c) a b c))
    (F : I → Fin b → Fin a → MvPolynomial (TripleMarks28 (expected a b c) a b c) ℂ)
    (hstable : StableRecord40 out (cross40 X Y))
    (hgen : Contact.Generic (fun z =>
      let S := LinearMap.ker (sectionMap28 z F)
      g + finrank ℂ S = a*b ∧
      (∀ i, Radial25 (z ∘ Sum.inl) i ∈ S) ∧
      recordSpan40 (cross40 X Y) z ≤ S ∧ v ≤ finrank ℂ (recordSpan40 (cross40 X Y) z)))
    (hsize : e + (a*b-g) ≤ N+v) :
    e*g ≤ (n+m)*(a+b) := by
  have hR (i) : sectionEq28 F (radPoly31 a b c i) := by
    apply section_generic28
    apply hgen.mono
    intro z hz
    rw [rad_value31]
    exact hz.2.1 i
  have hX (l) : sectionEq28 F (cross40 X Y l) := by
    apply section_generic28
    apply hgen.mono
    intro z hz
    exact hz.2.2.1 (Submodule.subset_span (Set.mem_range_self l))
  obtain ⟨z,⟨⟨hz,hu⟩,hp⟩,ha⟩ := (((hgen.and (record_symmetry40 (e:=e) out _
    hstable)).and (lift_open28 polar_marks38)).and (lift_open28
      (pencil_avoid39 (r:=expected a b c) (a:=a) (b:=b) hgate.2.2))).nonempty
  let S := LinearMap.ker (sectionMap28 z F)
  have h₀ : g+finrank ℂ S=a*b := hz.1
  have h₁ : v ≤ finrank ℂ (recordSpan40 (cross40 X Y) z) := hz.2.2.2
  have h₂ := bilinear_motion40 out X Y F hR hX z
  have h₃ : e + finrank ℂ S ≤ N + finrank ℂ (recordSpan40 (cross40 X Y) z) := by omega
  obtain ⟨he,C,hC,hu'⟩ := motion_incidence40 S
    (fun l => sectionValue28 z (cross40 X Y l)) (fun i => Radial25 (z ∘ Sum.inl) (out i))
    (fun i k => z (.inl (out i,.inl k))) _ (fun i => hz.2.1 (out i))
    (fun l => hz.2.2.1 (Submodule.subset_span (Set.mem_range_self l))) h₃ h₂ hu
  have hi := full_pencil39 S (z ∘ Sum.inl) hp ha hgate.2.1 hz.2.1 out C hC hgate.1 he
  have hQ : finrank ℂ ((Fin b → Fin a → ℂ) ⧸ S) = g := by
    have h₄ := Submodule.finrank_quotient_add_finrank S
    have h₅ : finrank ℂ (Fin b → Fin a → ℂ) = a*b := by
      rw [finrank_pi_fintype];simp [Nat.mul_comm b a]
    omega
  change finrank ℂ (incidence S (fun i k => (z ∘ Sum.inl) (out i,Sum.inl k)) C)
    ≤ finrank ℂ (Cost40 n m a b) at hu'
  rw [hi,finrank_top,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,hQ,cost_dimension40] at hu'
  exact hu'

#print axioms mixed_ceiling40
end
end RectangularH3.FortyEight

/-! A quantitative bound on the canonical mixed product space
of *any* symmetric word. The derivative, rank and permutation
conditions from the record argument are discharged on one open. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial Matrix
noncomputable section
variable {a b c r k p v g e K H w : ℕ}

theorem rank_open40 (X : Fin p → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ)
    (z : TripleMarks28 r a b c → ℂ) (h : v ≤ finrank ℂ (recordSpan40 X z)) :
    Contact.Generic (fun y => v ≤ finrank ℂ (recordSpan40 X y)) := by
  let A : Matrix (Fin b × Fin a) (Fin p) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
    Matrix.of fun t i => X i t.1 t.2
  have hi : Function.Injective (flat28 a b) := by
    intro x y he
    funext j l
    exact congrFun he (j,l)
  have hr (y : TripleMarks28 r a b c → ℂ) :
      Gale.rankC (A.map (eval y)) = finrank ℂ (recordSpan40 X y) := by
    have he : (A.map (eval y)).col = flat28 a b ∘ (fun i => sectionValue28 y (X i)) := rfl
    unfold Gale.rankC
    rw [Matrix.range_mulVecLin,he,Set.range_comp,← Submodule.map_span]
    exact (Submodule.equivMapOfInjective (flat28 a b) hi (recordSpan40 X y)).finrank_eq.symm
  apply (Gale.generic_rank_ge A z).mono
  intro y hy
  rw [hr,hr] at hy
  exact h.trans hy

theorem raised_dimension40 (u : KernelWord31 r a b c)
    (z : TripleMarks28 r a b c → ℂ) (i : Fin r)
    (hs : finrank ℂ (wordSpace31 u z) = r+H)
    (ht : finrank ℂ ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map
      (wordSpace31 u z).mkQ) = w) :
    finrank ℂ (raised40 u z i) = r+H+w := by
  let S := wordSpace31 u z
  let A := LinearMap.range (arm38 z i)
  have h₁ : A = LinearMap.range (pairMap28 (z ∘ Sum.inl) i) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact in_tangent30 z i (packLocal30 r c x)
    · rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨Sum.elim x y,rfl⟩
  have h₂ : (S ⊔ A : Submodule ℂ _).map S.mkQ = A.map S.mkQ := by
    apply le_antisymm _ (Submodule.map_mono le_sup_right)
    apply Submodule.map_le_iff_le_comap.mpr
    rw [Submodule.comap_map_mkQ]
  have h₃ := quotient_above28 (S ⊔ A) S le_sup_left
  rw [h₂] at h₃
  have h₄ : finrank ℂ (A.map S.mkQ)=w := by rw [h₁];exact ht
  change finrank ℂ (S ⊔ A : Submodule ℂ _) = _
  change finrank ℂ S = _ at hs
  omega

theorem outside_one40 (i : Fin r) : ∃ out : Fin (r-1) ↪ Fin r, i ∉ Set.range out := by
  classical
  let D := ({i} : Set (Fin r))ᶜ
  have hd : Fintype.card D = r-1 := by
    unfold D
    have hi : Fintype.card ({i} : Set (Fin r)) = 1 := by
      let _ : Unique ({i} : Set (Fin r)) :=
        ⟨⟨⟨i,rfl⟩⟩,fun x => Subtype.ext (show x.val=i from x.property)⟩
      exact Fintype.card_unique
    rw [Fintype.card_compl_set,Fintype.card_fin,hi]
  obtain ⟨e⟩ : Nonempty (Fin (r-1) ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by rw [hd,Fintype.card_fin])
  refine ⟨e.trans ⟨Subtype.val,Subtype.val_injective⟩,?_⟩
  rintro ⟨x,hx⟩
  exact (e x).property (show (e x).val ∈ ({i} : Set (Fin r)) from hx)

theorem mixed_bound40 (u : KernelWord31 (expected a b c) a b c) (hu : WordSym31 u)
    (i : Fin (expected a b c))
    (hg : Contact.Generic (fun z => g + finrank ℂ (raised40 u z i) = a*b))
    (hgate : PencilGate39 a b c (expected a b c-1) e K)
    (hsize : e + (a*b-g) ≤ (expected a b c-1)+v)
    (hcost : (a+b+(a+b))*(a+b) < e*g) :
    Contact.Generic (fun z => finrank ℂ (mixed40 u z i) < v) := by
  obtain ⟨out,hi⟩ := outside_one40 i
  obtain ⟨F,hF⟩ := raised_chart40 u i
  obtain ⟨X,hX⟩ := radical_chart40 u i
  obtain ⟨Y,hY⟩ := support_chart40 u i
  have hxy : Contact.Generic (fun z => recordSpan40 (cross40 X Y) z = mixed40 u z i) := by
    apply (hX.and hY).mono
    rintro z ⟨hx,hy⟩
    rw [cross_span40,hx,hy]
    rfl
  have hstable := stable_mixed40 u hu out i hi _ hxy
  apply hxy.mono
  intro z hz
  by_contra! h
  rw [← hz] at h
  apply (not_le_of_gt hcost)
  refine mixed_ceiling40 out hgate X Y F hstable ?_ hsize
  apply (((hg.and hF).and hxy).and (rank_open40 _ z h)).mono
  rintro y ⟨⟨⟨hy,he⟩,hx⟩,hr⟩
  dsimp only
  rw [he]
  refine ⟨hy,fun j => Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_range_self j))),?_,hr⟩
  rw [hx]
  exact mixed_sub40 _ _ _

#print axioms rank_open40
#print axioms raised_dimension40
#print axioms outside_one40
#print axioms mixed_bound40
end
end RectangularH3.FortyEight
