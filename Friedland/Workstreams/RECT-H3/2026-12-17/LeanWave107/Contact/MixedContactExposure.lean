import FreeColumns28
import MixedContactSeparation
import Mathlib.Logic.Equiv.Fintype

/-!
# FORTYEIGHT §2: exposing both axes on a single generic open

For a polynomial direction at every label, equivariant in the sense
of WordSym31, no independence between the directions and the marks
is imposed. The choices may use *all* marks. We need only one
nonstationary projective first velocity per marked singleton, and
the ordinary spanning assertions for the two complete mark lists.
-/

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Matrix Submodule
noncomputable section
variable {σ A I R : Type*} {p k r : ℕ}

/-- A list of polynomial vectors in a common parameter space. -/
abbrev Rows (σ R A : Type*) := R → A → MvPolynomial σ ℂ

def val (W : Rows σ R A) (z : σ → ℂ) : R → A → ℂ :=
  fun i => eval z ∘ W i

def mat (W : Rows σ R A) : Matrix A R (MvPolynomial σ ℂ) :=
  Matrix.of fun j i => W i j

def Spanning [Fintype R] (W : Rows σ R A) :=
  Contact.Generic (fun z : σ → ℂ => Function.Surjective ((mat W).map (eval z)).mulVec)

def Equivariant (act : Equiv.Perm R → Equiv.Perm σ) (W : Rows σ R A) :=
  ∀ (g : Equiv.Perm R) (z : σ → ℂ) i, val W (z ∘ act g) i = val W z (g i)

/-- The ordinary mark input needs no moving-rank hypothesis. -/
theorem axes_span {a : ℕ} (h : a ≤ r) (e : Fin r × Fin a ↪ σ) :
    Spanning (fun (i : Fin r) (j : Fin a) => X (e (i,j))) := by
  let f : Fin a ↪ Fin r := Fin.castLEEmb h
  let z : σ → ℂ := Function.extend e
    (fun u : Fin r × Fin a => if u.1 = f u.2 then (1 : ℂ) else 0) 0
  apply Contact.generic_surjective
  refine ⟨z,fun x => ⟨Function.extend f x 0,?_⟩⟩
  funext j
  simpa [mat,z,Matrix.mulVec,dotProduct,e.injective.extend_apply,ite_mul] using
    f.injective.extend_apply x 0 j

/-- A tiny pullback like MarkReindex.generic_reindex, specialized to
    permutations, to avoid pulling the separate centered pencil into this branch. -/
private theorem changeVars (e : Equiv.Perm σ) {P : (σ → ℂ) → Prop} (h : Contact.Generic P) :
    Contact.Generic (fun z => P (z ∘ e)) := by
  obtain ⟨f,hf,force⟩ := h
  refine ⟨rename e f,?_,fun z hz => force _ (by simpa only [eval_rename] using hz)⟩
  intro he
  exact hf ((rename_injective e e.injective) (by simpa using he))

/-- Apply the checked free-column lemma with no dependence restrictions
    between the families W and X. -/
theorem expose [Fintype I] [Fintype A] (W : Rows σ I A) (X : Rows σ (Fin r) A)
    (h : Spanning X) (hd : p + Fintype.card I ≤ Fintype.card A) :
    ∃ e : Fin p ↪ Fin r, Contact.Generic (fun z : σ → ℂ =>
      LinearIndependent ℂ ((span ℂ (Set.range (val W z))).mkQ ∘ val X z ∘ e)) := by
  obtain ⟨e,he⟩ := free_columns28 (mat W) (mat X) h hd
  refine ⟨e,he.mono ?_⟩
  intro z hz
  rw [Matrix.range_mulVecLin] at hz
  exact hz

private theorem prefixFixed (i : Fin r) (e : Fin p ↪ Fin r) (h : i ∉ Set.range e) :
    Function.Injective (Sum.elim (fun _ : Unit => i) e) := by
  rintro (j|j) (l|l) he
  · exact congrArg Sum.inl (Subsingleton.elim j l)
  · exact False.elim (h ⟨l,he.symm⟩)
  · exact False.elim (h ⟨j,he⟩)
  · exact congrArg Sum.inr (e.injective he)

private theorem disjoint_span (Q : Submodule ℂ (A → ℂ)) (W : Fin p → A → ℂ)
    (hli : LinearIndependent ℂ (Q.mkQ ∘ W)) (v : A → ℂ)
    (hm : v ∈ Q) (h : v ∈ span ℂ (Set.range W)) : v = 0 := by
  obtain ⟨f,rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp h
  have he : Q.mkQ (∑ l, f l • W l) = 0 := (Quotient.mk_eq_zero Q).mpr hm
  simp only [map_sum,map_smul] at he
  have hf := Fintype.linearIndependent_iff.mp hli f he
  simp [hf]

theorem first_axis [Fintype A] (act : Equiv.Perm (Fin r) → Equiv.Perm σ)
    (X U : Rows σ (Fin r) A) (hX : Spanning X)
    (hx : Equivariant act X) (hu : Equivariant act U)
    (t : Fin p ↪ Fin r) (i : Fin r) (hi : i ∉ Set.range t)
    (hp : p + 2 ≤ Fintype.card A)
    (hv : Contact.Generic (fun z => val X z i ≠ 0 ∧ val U z i ∉ span ℂ {val X z i})) :
    Contact.Generic (fun z =>
      val X z i ∉ span ℂ (Set.range (val X z ∘ t)) ∧
      val U z i ∉ span ℂ (insert (val X z i) (Set.range (val X z ∘ t)))) := by
  let W : Rows σ Bool A := fun b => cond b (X i) (U i)
  obtain ⟨e,he⟩ := expose (p := p) W X hX (by simpa using hp)
  have hxW (z) : val X z i ∈ span ℂ (Set.range (val W z)) :=
    subset_span ⟨true,rfl⟩
  have huW (z) : val U z i ∈ span ℂ (Set.range (val W z)) :=
    subset_span ⟨false,rfl⟩
  have hei : i ∉ Set.range e := by
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    rintro ⟨l,hl⟩
    obtain ⟨z,hz⟩ := he.nonempty
    apply hz.ne_zero l
    simp only [Function.comp_apply,hl]
    exact (Quotient.mk_eq_zero _).mpr (hxW z)
  have hg : Contact.Generic (fun z =>
      val X z i ∉ span ℂ (Set.range (val X z ∘ e)) ∧
      val U z i ∉ span ℂ (insert (val X z i) (Set.range (val X z ∘ e)))) := by
    apply (he.and hv).mono
    rintro z ⟨hl,hn,hn'⟩
    have hd := disjoint_span _ (val X z ∘ e) hl
    refine ⟨fun hm => hn (hd _ (hxW z) hm),?_⟩
    intro hm
    obtain ⟨a,v,hv',he'⟩ := mem_span_insert.mp hm
    have hv0 : v ∈ span ℂ (Set.range (val W z)) := by
      rw [eq_sub_iff_add_eq'.mpr he'.symm]
      exact Submodule.sub_mem _ (huW z) (Submodule.smul_mem _ a (hxW z))
    rw [hd _ hv0 hv',add_zero] at he'
    exact hn' (mem_span_singleton.mpr ⟨a,he'.symm⟩)
  obtain ⟨g,hg'⟩ := Equiv.Perm.exists_extending_pair _ _
    (prefixFixed i e hei) (prefixFixed i t hi)
  have hgi : g i = i := hg' (.inl ())
  have hge (l) : g (e l) = t l := hg' (.inr l)
  apply (changeVars (act g) hg).mono
  intro z hz
  have hc : val X (z ∘ act g) ∘ e = val X z ∘ t := by
    funext l
    rw [Function.comp_apply,Function.comp_apply,hx g z,hge]
  rw [hc,hx g z,hu g z,hgi] at hz
  exact hz

variable {B : Type*}

/-- For this tuple the full second marks and the other singleton marks
    and velocities, as one polynomial list. -/
def blockerList (Y V : Rows σ (Fin r) B) (t : Fin p ↪ Fin r)
    (s : Fin k ↪ Fin r) (i : Fin k) :
    Rows σ (Fin p ⊕ ({j : Fin k // j ≠ i} ⊕ {j : Fin k // j ≠ i})) B :=
  Sum.elim (Y ∘ t) (Sum.elim (fun j => Y (s j.val)) (fun j => V (s j.val)))

theorem blockers_eq (Y V : Rows σ (Fin r) B) (t : Fin p ↪ Fin r)
    (s : Fin k ↪ Fin r) (i : Fin k) (z : σ → ℂ) :
    span ℂ (Set.range (val (blockerList Y V t s i) z)) =
      blockers (val Y z ∘ t) (val Y z ∘ s) (val V z ∘ s) i := by
  unfold blockers
  congr 1
  ext v
  constructor
  · rintro ⟨j|j|j,rfl⟩
    · exact Or.inl (Or.inl ⟨j,rfl⟩)
    · exact Or.inl (Or.inr ⟨j.val,j.property,rfl⟩)
    · exact Or.inr ⟨j.val,j.property,rfl⟩
  · rintro ((⟨j,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩)
    · exact ⟨.inl j,rfl⟩
    · exact ⟨.inr (.inl ⟨j,hj⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨j,hj⟩),rfl⟩

theorem second_axis [Fintype B] (act : Equiv.Perm (Fin r) → Equiv.Perm σ)
    (Y V : Rows σ (Fin r) B) (hY : Spanning Y)
    (hy : Equivariant act Y) (hv : Equivariant act V)
    (t : Fin p ↪ Fin r) (s : Fin k ↪ Fin r) (i : Fin k)
    (hi : s i ∉ Set.range t) (hb : p + 2*(k-1) < Fintype.card B) :
    Contact.Generic (fun z =>
      val Y z (s i) ∉ blockers (val Y z ∘ t) (val Y z ∘ s) (val V z ∘ s) i) := by
  let W := blockerList Y V t s i
  have hc : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun j => j = i))
  obtain ⟨e,he⟩ := expose (p := 1) W Y hY (by
    simp only [Fintype.card_sum,Fintype.card_fin,hc]
    omega)
  have hn : Contact.Generic (fun z => val Y z (e 0) ∉ span ℂ (Set.range (val W z))) :=
    he.mono (fun _ hl h => hl.ne_zero 0 ((Quotient.mk_eq_zero _).mpr h))
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨z,hz⟩ := hn.nonempty
  let g := Equiv.swap (e 0) (s i)
  have heq : g (e 0) = s i := Equiv.swap_apply_left _ _
  have gt (j) : g (t j) = t j := by
    apply Equiv.swap_apply_of_ne_of_ne _ (fun h => hi ⟨j,h⟩)
    intro h
    apply hz
    rw [← h]
    exact subset_span ⟨.inl j,rfl⟩
  have gs (j : {l : Fin k // l ≠ i}) : g (s j.val) = s j.val := by
    apply Equiv.swap_apply_of_ne_of_ne _ (s.injective.ne j.property)
    intro h
    apply hz
    rw [← h]
    exact subset_span ⟨.inr (.inl j),rfl⟩
  apply (changeVars (act g) hn).mono
  intro w hw
  have hw' : val W (w ∘ act g) = val W w := by
    funext j
    rcases j with j|j|j
    · exact (hy g w (t j)).trans (congrArg (val Y w) (gt j))
    · exact (hy g w (s j.val)).trans (congrArg (val Y w) (gs j))
    · exact (hv g w (s j.val)).trans (congrArg (val V w) (gs j))
  rw [hw',hy g w,heq] at hw
  rw [← blockers_eq]
  exact hw


/-- A single witnessed nonstationary label suffices. We reindex the
    *same* polynomial direction, rather than choosing a new one at
    every requested label. -/
theorem one_nonradial (act : Equiv.Perm (Fin r) → Equiv.Perm σ)
    (X U : Rows σ (Fin r) A) (hx : Equivariant act X) (hu : Equivariant act U)
    (h : ∃ z i, val X z i ≠ 0 ∧ val U z i ∉ span ℂ {val X z i}) (l : Fin r) :
    Contact.Generic (fun z => val X z l ≠ 0 ∧ val U z l ∉ span ℂ {val X z l}) := by
  obtain ⟨z,i,hx0,hu0⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, val X z i j ≠ 0 := by
    by_contra! hn
    exact hx0 (funext hn)
  obtain ⟨m,hm⟩ : ∃ m, val U z i m * val X z i j ≠ val U z i j * val X z i m := by
    by_contra! hn
    apply hu0
    apply mem_span_singleton.mpr
    refine ⟨val U z i j / val X z i j,?_⟩
    funext m
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hj]
    exact (hn m).symm
  let F := U i m * X i j - U i j * X i m
  have hF : F ≠ 0 := by
    intro e
    apply hm
    have hh := congrArg (eval z) e
    rw [map_zero] at hh
    unfold F at hh
    rw [map_sub,map_mul,map_mul] at hh
    exact sub_eq_zero.mp hh
  have hg : Contact.Generic (fun w => val X w i ≠ 0 ∧ val U w i ∉ span ℂ {val X w i}) := by
    refine ⟨F,hF,?_⟩
    intro w hw
    have he : val U w i m * val X w i j ≠ val U w i j * val X w i m := by
      unfold F at hw
      rw [map_sub,map_mul,map_mul] at hw
      exact sub_ne_zero.mp hw
    constructor
    · intro hh
      exact he (by simp [hh])
    · intro hh
      obtain ⟨t,ht⟩ := mem_span_singleton.mp hh
      apply he
      rw [← ht,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      ring
  let g := Equiv.swap i l
  apply (changeVars (act g) hg).mono
  intro w hw
  rw [hx g w,hu g w,show g i = l from Equiv.swap_apply_left _ _] at hw
  exact hw

#print axioms one_nonradial

#print axioms axes_span
#print axioms first_axis
#print axioms second_axis
end
end RectangularH3.FortyEight.Mixed
