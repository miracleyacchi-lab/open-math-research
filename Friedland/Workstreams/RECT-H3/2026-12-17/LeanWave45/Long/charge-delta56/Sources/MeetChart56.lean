import ContactGeometry40
import JointFlag36

/-! A square polynomial equation chart for the intersection of any
subfamily of the raised tangent spaces, with constant generic rank. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

def inside56 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) := ⨅ i ∈ I, raised40 u z i

theorem inside_chart56 (u : KernelWord31 r a b c) (I : Finset (Fin r)) :
    ∃ (F : Eqns30 r a b c) (d : ℕ), Contact.Generic (fun z =>
      LinearMap.ker (sectionMap28 z F) = inside56 u z I ∧ finrank ℂ (inside56 u z I)=d) := by
  classical
  choose G hG using fun i => raised_chart40 u i
  let A : Matrix (↥I × (Fin b × Fin a)) (Fin b × Fin a)
      (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
    Matrix.of fun p j => G p.1.val p.2 j.1 j.2
  obtain ⟨K,_,hK⟩ := polynomial_charts28 A
  obtain ⟨_,F,hF⟩ := polynomial_charts28 K
  let F' : Eqns30 r a b c := fun l j k => F l (j,k)
  obtain ⟨z₀,h₀⟩ := (max_rank28 K).nonempty
  refine ⟨F',Gale.rankC (K.map (eval z₀)),?_⟩
  apply ((((Contact.generic_forall hG).and hK).and hF).and (max_rank28 K)).mono
  rintro z ⟨⟨⟨hz,hk⟩,hf⟩,hmax⟩
  have he (y : Pair31 a b) :
      flat28 a b y ∈ LinearMap.ker (A.map (eval z)).mulVecLin ↔ y ∈ inside56 u z I := by
    have hm (i : ↥I) (l : Fin b × Fin a) :
        (A.map (eval z)).mulVecLin (flat28 a b y) (i,l) = sectionMap28 z (G i.val) y l := by
      simp [A,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sectionMap28,flat28]
    rw [LinearMap.mem_ker]
    simp only [inside56,Submodule.mem_iInf]
    constructor
    · intro h i hi
      rw [← hz i,LinearMap.mem_ker]
      funext l
      exact (hm ⟨i,hi⟩ l).symm.trans (congrFun h _)
    · intro h
      funext ⟨i,l⟩
      rw [hm]
      exact congrFun (LinearMap.mem_ker.mp (show y∈LinearMap.ker (sectionMap28 z (G i.val))
        by rw [hz];exact h _ i.property)) l
  constructor
  · ext y
    have hv : (F.map (eval z)).mulVecLin (flat28 a b y) = sectionMap28 z F' y := by
      funext l
      simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sectionMap28,F',flat28]
    rw [LinearMap.mem_ker,← hv,← LinearMap.mem_ker,hf.2,hk.1,he]
  · have hu : Function.Injective (flat28 a b) := by
      intro x y h
      funext j k
      exact congrFun h (j,k)
    have hr : LinearMap.range (K.map (eval z)).mulVecLin =
        (inside56 u z I).map (flat28 a b) := by
      rw [hk.1]
      apply le_antisymm
      · intro x hx
        exact ⟨fun j k => x (j,k),(he (fun j k => x (j,k))).mp hx,rfl⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact (he x).mpr hx
    rw [(Submodule.equivMapOfInjective (flat28 a b) hu (inside56 u z I)).finrank_eq,
      ← hr]
    exact (h₀ z).antisymm (hmax z₀)

theorem inside_symmetric56 (u : KernelWord31 r a b c) (hu : WordSym31 u) :
    Contact.Generic (fun z => ∀ (I : Finset (Fin r)) (i j : Fin r), i ∉ I → j ∉ I →
      finrank ℂ (inside56 u z (insert i I)) = finrank ℂ (inside56 u z (insert j I))) := by
  classical
  apply Contact.generic_forall
  intro I
  apply Contact.generic_forall
  intro i
  apply Contact.generic_forall
  intro j
  let τ := Equiv.swap i j
  obtain ⟨_,d,h⟩ := inside_chart56 u (insert i I)
  apply (h.and (OneSided.generic_reindex (moveTriples28 a b c τ) _ h)).mono
  rintro z ⟨h₁,h₂⟩ hi hj
  have ht (k) (hk : k ∈ I) : τ k = k :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))
  have hm (l) : τ l ∈ insert j I ↔ l ∈ insert i I := by
    rw [← show τ i = j from Equiv.swap_apply_left _ _,Finset.mem_insert,
      Finset.mem_insert,τ.injective.eq_iff]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · intro h
      have hh : τ l=l := τ.injective (ht _ h)
      rwa [← hh]
    · intro h
      rwa [ht _ h]
  have hx (l) : raised40 u (z ∘ moveTriples28 a b c τ) l = raised40 u z (τ l) := by
    unfold raised40
    rw [word_equivariant31 u hu z τ]
    rfl
  have he : inside56 u (z ∘ moveTriples28 a b c τ) (insert i I) = inside56 u z (insert j I) := by
    ext v
    simp only [inside56,Submodule.mem_iInf,hx]
    refine ⟨?_,fun h l hl => h _ ((hm l).mpr hl)⟩
    intro h l
    obtain ⟨l,rfl⟩ := τ.surjective l
    exact fun hl => h l ((hm l).mp hl)
  rw [← he]
  exact h₁.2.trans h₂.2.symm

#print axioms inside_chart56
#print axioms inside_symmetric56
end
end RectangularH3.FortyEight
