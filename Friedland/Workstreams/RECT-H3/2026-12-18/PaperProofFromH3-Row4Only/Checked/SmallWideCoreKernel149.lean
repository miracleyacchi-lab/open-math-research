import SmallWideCoreCotangent149
import Mathlib.LinearAlgebra.Span.Basic

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
open Submodule
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

abbrev LocalPair149 (n : G → ℕ) (p : ℕ) (g : G) := Fin p → Fin (n g) → ℂ
abbrev GlobalPair149 (n : G → ℕ) (p : ℕ) := Fin p → Col149 n → ℂ

def readBlock149 (g : G) : GlobalPair149 n p →ₗ[ℂ] LocalPair149 n p g where
  toFun v i j := v i ⟨g,j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def writeBlock149 (g : G) : LocalPair149 n p g →ₗ[ℂ] GlobalPair149 n p where
  toFun v i j := if he : g = j.1 then v i (he.symm ▸ j.2) else 0
  map_add' _ _ := by
    funext i j
    by_cases h : g = j.1 <;> simp [h]
  map_smul' _ _ := by
    funext i j
    by_cases h : g = j.1 <;> simp [h]

omit [Fintype G] in
@[simp] theorem read_write_same149 (g : G) (u : LocalPair149 n p g) :
    readBlock149 g (writeBlock149 g u) = u := by
  funext i j
  simp [readBlock149,writeBlock149]

omit [Fintype G] in
theorem read_write_other149 (g h : G) (hne : h ≠ g) (u : LocalPair149 n p h) :
    readBlock149 g (writeBlock149 h u) = 0 := by
  funext i j
  simp [readBlock149,writeBlock149,hne]

theorem write_read_sum149 (v : GlobalPair149 n p) :
    (∑ g, writeBlock149 g (readBlock149 g v)) = v := by
  classical
  funext i w
  obtain ⟨g,j⟩ := w
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single g]
  · simp [readBlock149,writeBlock149]
  · intro s _ hsg
    simp [writeBlock149,hsg]
  · simp

def blockRadial149 (D : Blocks149 n q R p) (g : G) (l : Fin (R g)) : LocalPair149 n p g :=
  fun i j => D.x ⟨g,l⟩ i * D.y g l j

def literalRadial149 (D : Blocks149 n q R p) (l : Label149 R) : GlobalPair149 n p :=
  fun i j => D.x l i * D.globalY l j

omit [Fintype G] in
theorem write_radial149 (D : Blocks149 n q R p) (g : G) (l : Fin (R g)) :
    writeBlock149 g (blockRadial149 D g l) = literalRadial149 D ⟨g,l⟩ := by
  funext i j
  by_cases h : g = j.1 <;> simp [writeBlock149,blockRadial149,literalRadial149,Blocks149.globalY,h]

/-- The checked witnesses remain literal independent rank-one products
after padding into missing columns. -/
theorem independent_core_blocks149 (D : Blocks149 n q R p)
    (h : ∀ g, LinearIndependent ℂ (blockRadial149 D g)) :
    LinearIndependent ℂ (literalRadial149 D) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw l
  obtain ⟨g,l⟩ := l
  apply Fintype.linearIndependent_iff.mp (h g) (fun j => w ⟨g,j⟩) _ l
  have he := congrArg (readBlock149 (n := n) (p := p) g) hw
  rw [map_sum,map_zero,Fintype.sum_sigma,Finset.sum_eq_single g] at he
  · simpa only [map_smul,← write_radial149,read_write_same149] using he
  · intro s _ hsg
    simp only [map_smul,← write_radial149,read_write_other149 g s hsg,smul_zero,Finset.sum_const_zero]
  · simp

/-- Direct sum of the checked quotient maps has exactly the span of
actual global rank-one products as kernel. No extra ambient relations. -/
theorem core_quotient_kernel149 (D : Blocks149 n q R p)
    (F : ∀ g, LocalPair149 n p g →ₗ[ℂ] (Fin (q g) → ℂ))
    (hKer : ∀ g, LinearMap.ker (F g) = span ℂ (Set.range (blockRadial149 D g))) :
    ∃ J : GlobalPair149 n p →ₗ[ℂ] (Out149 q → ℂ),
      (∀ v g d, J v ⟨g,d⟩ = F g (readBlock149 g v) d) ∧
      LinearMap.ker J = span ℂ (Set.range (literalRadial149 D)) ∧
      ((∀ g, Function.Surjective (F g)) → Function.Surjective J) := by
  classical
  let J : GlobalPair149 n p →ₗ[ℂ] (Out149 q → ℂ) :=
    { toFun := fun v d => F d.1 (readBlock149 d.1 v) d.2
      map_add' u v := by funext d; simp
      map_smul' c v := by funext d; simp }
  refine ⟨J,fun _ _ _ => rfl,?_ ,?_⟩
  · apply le_antisymm
    · intro x hx
      have h0 := LinearMap.mem_ker.mp hx
      rw [← write_read_sum149 x]
      apply Submodule.sum_mem
      intro g _
      have hk : readBlock149 g x ∈ LinearMap.ker (F g) :=
        LinearMap.mem_ker.mpr (funext (fun j => congrFun h0 ⟨g,j⟩))
      rw [hKer] at hk
      have hW := Submodule.mem_map_of_mem (f := writeBlock149 g) hk
      rw [map_span,← Set.range_comp] at hW
      refine span_mono ?_ hW
      rintro w ⟨l,rfl⟩
      exact ⟨⟨g,l⟩, (write_radial149 D g l).symm⟩
    · apply span_le.mpr
      rintro _ ⟨⟨g,l⟩,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext d
      obtain ⟨s,j⟩ := d
      change F s (readBlock149 s (literalRadial149 D ⟨g,l⟩)) j = 0
      rw [← write_radial149]
      by_cases he : g = s
      · subst s
        rw [read_write_same149]
        have hm : blockRadial149 D g l ∈ LinearMap.ker (F g) := by
          rw [hKer]
          exact subset_span (Set.mem_range_self l)
        exact congrFun (LinearMap.mem_ker.mp hm) j
      · rw [read_write_other149 s g he,map_zero]
        rfl
  · intro hs x
    choose w hw using (fun g => hs g (fun d => x ⟨g,d⟩))
    refine ⟨∑ g, writeBlock149 g (w g),?_⟩
    funext d
    obtain ⟨g,j⟩ := d
    change F g (readBlock149 g (∑ s, writeBlock149 s (w s))) j = x ⟨g,j⟩
    rw [map_sum,Finset.sum_eq_single g]
    · rw [read_write_same149,hw]
    · intro s _ hsg
      exact read_write_other149 g s hsg (w s)
    · simp

#print axioms independent_core_blocks149
#print axioms core_quotient_kernel149
end
end RectangularH3.FortyEight.SmallWide
