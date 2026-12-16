import FoldRestriction52

/-! Openness for rectangular prescriptions with a variable correction
space at each wire. All the right-hand sides are realized at once. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section

structure Panel57 (ι κ σ : Type) (a b : ℕ) where
  signal : ι → Fin b → Fin a → MvPolynomial σ ℂ
  correction : ι → κ → Fin b → Fin a → MvPolynomial σ ℂ

namespace Panel57
open Layout52
variable {ι κ σ : Type} {a b : ℕ} [DecidableEq ι]
  (D : Panel57 ι κ σ a b) (z : σ → ℂ)

def samples (i : ι) : Pair31 a b := sectionValue28 z (D.signal i)
def adjust (i : ι) (j : κ) : Pair31 a b := sectionValue28 z (D.correction i j)
def cost (i : ι) := Submodule.span ℂ (Set.range (D.adjust z i))
def Controls : Prop :=
  ∀ X : ι → Pair31 a b, ∃ T : Pair31 a b →ₗ[ℂ] Pair31 a b,
    ∀ i, T (D.samples z i)-X i ∈ D.cost z i

def cell (u : FCell52 a b) : Pair31 a b →ₗ[ℂ] (ι → Pair31 a b) :=
  LinearMap.pi fun i => coord u (D.samples z i) • LinearMap.id
def cellOne57 (i : ι) : Pair31 a b →ₗ[ℂ] (ι → Pair31 a b) :=
  LinearMap.pi fun j => if j=i then LinearMap.id else 0

def gens : (FCell52 a b × FCell52 a b ⊕ ι × κ) → (ι → Pair31 a b) :=
  Sum.elim (fun t => D.cell z t.1 (basis52 t.2))
    (fun t => cellOne57 t.1 (D.adjust z t.1 t.2))

def space := Submodule.span ℂ (Set.range (D.gens z))

theorem one_in (i : ι) (v : Pair31 a b) (h : v ∈ D.cost z i) :
    cellOne57 i v ∈ D.space z := by
  have hr : D.cost z i ≤ (D.space z).comap (cellOne57 i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (f:=D.gens z) (.inr (i,j)))
  exact hr h

theorem operator_in (T : Pair31 a b →ₗ[ℂ] Pair31 a b) :
    T ∘ D.samples z ∈ D.space z := by
  have he : T ∘ D.samples z = ∑ t, D.cell z t (T (basis52 t)) := by
    funext i
    rw [Function.comp_apply,← coord_expand (D.samples z i),map_sum,Finset.sum_apply]
    simp only [cell,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.id_apply,map_smul]
  rw [he]
  apply Submodule.sum_mem
  intro u _
  rw [← coord_expand (T (basis52 u)),map_sum]
  apply Submodule.sum_mem
  intro v _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self
    (f:=D.gens z) (.inl (u,v))))

theorem controls_top [Fintype ι] (h : D.Controls z) : D.space z = ⊤ := by
  apply top_unique
  intro W _
  obtain ⟨T,hT⟩ := h W
  have he : W = T ∘ D.samples z - ∑ i, cellOne57 i (T (D.samples z i)-W i) := by
    funext i
    rw [Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp [cellOne57]
    · intro j _ hj
      simp [cellOne57,Ne.symm hj]
    · simp
  rw [he]
  exact Submodule.sub_mem _ (D.operator_in z T)
    (Submodule.sum_mem _ (fun i _ => D.one_in z _ _ (hT i)))

def covered : Submodule ℂ (ι → Pair31 a b) where
  carrier := {W | ∃ T : Pair31 a b →ₗ[ℂ] Pair31 a b, ∀ i,
    T (D.samples z i)-W i ∈ D.cost z i}
  zero_mem' := ⟨0,by intro i;simp⟩
  add_mem' := by
    rintro X Y ⟨T,hT⟩ ⟨U,hU⟩
    refine ⟨T+U,fun i => ?_⟩
    rw [LinearMap.add_apply,Pi.add_apply,add_sub_add_comm]
    exact Submodule.add_mem _ (hT i) (hU i)
  smul_mem' := by
    rintro t X ⟨T,hT⟩
    refine ⟨t • T,fun i => ?_⟩
    rw [LinearMap.smul_apply,Pi.smul_apply,← smul_sub]
    exact Submodule.smul_mem _ _ (hT i)

theorem one_covered (i : ι) (v : Pair31 a b) (h : v ∈ D.cost z i) :
    cellOne57 i v ∈ D.covered z := by
  refine ⟨0,fun j => ?_⟩
  by_cases he : j=i
  · subst j
    simpa [cellOne57] using Submodule.neg_mem _ h
  · simp [cellOne57,he]

theorem top_controls (h : D.space z=⊤) : D.Controls z := by
  have hl : D.space z ≤ D.covered z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(⟨u,v⟩|⟨i,j⟩),rfl⟩
    · refine ⟨(coord u).smulRight (basis52 v),fun i => ?_⟩
      change coord u (D.samples z i) • basis52 v - coord u (D.samples z i) • basis52 v ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    · exact D.one_covered z i _ (Submodule.subset_span
        (Set.mem_range_self (f:=D.adjust z i) j))
  rw [h] at hl
  exact fun X => hl (Submodule.mem_top : X ∈ (⊤ : Submodule ℂ (ι → Pair31 a b)))

def fullMatrix : Matrix (ι × FCell52 a b) (FCell52 a b × FCell52 a b ⊕ ι × κ)
    (MvPolynomial σ ℂ) :=
  Matrix.of fun w => Sum.elim
    (fun t => D.signal w.1 t.1.1 t.1.2 * C (basis52 t.2 w.2.1 w.2.2))
    (fun t => if w.1=t.1 then D.correction t.1 t.2 w.2.1 w.2.2 else 0)

def flatten : (ι → Pair31 a b) →ₗ[ℂ] (ι × FCell52 a b → ℂ) where
  toFun v t := v t.1 t.2.1 t.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


theorem full_value :
    (D.fullMatrix.map (eval z)).col = flatten ∘ D.gens z := by
  funext v w
  rcases v with ⟨i,j⟩|⟨t,j⟩
  · change eval z (D.signal w.1 i.1 i.2 * C (basis52 j w.2.1 w.2.2)) =
      D.cell z i (basis52 j) w.1 w.2.1 w.2.2
    rw [map_mul,eval_C]
    rfl
  · by_cases h : w.1=t <;>
      simp [fullMatrix,Matrix.col,flatten,gens,cellOne57,adjust,sectionValue28,h]

variable [Fintype ι] [Fintype κ]

theorem full_rank :
    Gale.rankC (D.fullMatrix.map (eval z)) = finrank ℂ (D.space z) := by
  have hi : Function.Injective (flatten (ι:=ι) (a:=a) (b:=b)) := by
    intro x y he
    funext i j l
    exact congrFun he (i,j,l)
  unfold Gale.rankC
  rw [Matrix.range_mulVecLin,D.full_value z,Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ hi (D.space z)).finrank_eq.symm


theorem generic_controls (h : D.Controls z) : Contact.Generic D.Controls := by
  apply (Gale.generic_rank_ge D.fullMatrix z).mono
  intro x hx
  rw [D.full_rank,D.full_rank,D.controls_top z h,finrank_top] at hx
  exact D.top_controls x (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hx))

#print axioms full_value
#print axioms generic_controls
end Panel57
end
end RectangularH3.FortyEight
