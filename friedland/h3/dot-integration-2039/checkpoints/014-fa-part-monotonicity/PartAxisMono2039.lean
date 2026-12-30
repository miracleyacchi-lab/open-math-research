import PartMono2039

open RectangularH3 RectangularH3.Gale RectangularH3.Nodal
namespace FACombo
noncomputable section
open scoped BigOperators

/-- A zero extension to actual coordinates contributes no extra summand. -/
lemma sumExtendMul2039 {I J : Type*} [Fintype I] [Fintype J]
    (e : I ↪ J) (x : J → ℂ) (f : I → ℂ) :
    (∑ j : J, x j * Function.extend e f (fun _ => 0) j) =
      ∑ i : I, x (e i) * f i := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map e, x j * Function.extend e f (fun _ => 0) j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : j ∉ Set.range e := by
        simpa [Finset.mem_map] using hj
      rw [Function.extend_apply' _ _ _ h, mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      rw [e.injective.extend_apply]

/-- Shrink both tensor-factor spaces to true coordinate subspaces.
Pad smaller conormal matrices by zeros, then use the original, actual
owner marks and full-radial conditions.  No new witness is assumed. -/
theorem partMonoAxes2039 {a b a' b' r n k : ℕ} (ha : a'≤a) (hb : b'≤b)
    (p : Part a b r n k) : Part a' b' r n k := by
  classical
  obtain ⟨e,G,x,y,good⟩ := p
  let ia : Fin a' ↪ Fin a := Fin.castLEEmb ha
  let ib : Fin b' ↪ Fin b := Fin.castLEEmb hb
  let X (t : Fin r) (u : Fin a') := x t (ia u)
  let Y (t : Fin r) (v : Fin b') := y t (ib v)
  refine ⟨e,G,X,Y,?_⟩
  intro F hF hr
  let E (t : Fin n) : Fin b → Fin a → ℂ :=
    Function.extend ib
      (fun j => Function.extend ia (F t j) (fun _ => 0)) (fun _ => 0)
  have row (t : Fin n) (j : Fin b') :
      E t (ib j) = Function.extend ia (F t j) (fun _ => 0) := ib.injective.extend_apply _ _ _
  have offB (t : Fin n) (j : Fin b) (hj : j ∉ Set.range ib) : E t j = 0 :=
    Function.extend_apply' _ _ _ hj
  have cell (t : Fin n) (j : Fin b') (i : Fin a') : E t (ib j) (ia i) = F t j i := by
    rw [row,ia.injective.extend_apply]
  have offA (t : Fin n) (j : Fin b) (i : Fin a) (hi : i ∉ Set.range ia) : E t j i = 0 := by
    by_cases hj : j ∈ Set.range ib
    · obtain ⟨v,rfl⟩ := hj
      rw [row,Function.extend_apply' _ _ _ hi]
    · rw [offB _ _ hj]
      rfl
  have column (t : Fin n) (i : Fin a') (j : Fin b) :
      E t j (ia i) = Function.extend ib (fun v => F t v i) (fun _ => 0) j := by
    by_cases hj : j ∈ Set.range ib
    · obtain ⟨v,rfl⟩ := hj
      rw [cell,ib.injective.extend_apply]
    · rw [offB _ _ hj,Function.extend_apply' _ _ _ hj]
      rfl
  have inner (t : Fin n) (u : Fin r) (j : Fin b) :
      (∑ i : Fin a, x u i * E t j i) =
        Function.extend ib (fun v => ∑ i : Fin a', X u i * F t v i) (fun _ => 0) j := by
    by_cases hj : j ∈ Set.range ib
    · obtain ⟨v,rfl⟩ := hj
      rw [row,ib.injective.extend_apply]
      exact sumExtendMul2039 ia (x u) (F t v)
    · rw [offB _ _ hj,Function.extend_apply' _ _ _ hj]
      simp
  have ann (t : Fin n) : Ann x y (e t) (E t) := by
    obtain ⟨rad,armA,armB⟩ := hF t
    refine ⟨?_,?_,?_⟩
    · intro u
      simp only [inner]
      rw [sumExtendMul2039 ib]
      exact rad u
    · intro i
      by_cases hi : i ∈ Set.range ia
      · obtain ⟨v,rfl⟩ := hi
        simp only [column]
        rw [sumExtendMul2039 ib]
        exact armA v
      · simp [offA _ _ _ hi]
    · intro j
      by_cases hj : j ∈ Set.range ib
      · obtain ⟨v,rfl⟩ := hj
        rw [row,sumExtendMul2039 ia]
        exact armB v
      · simp [offB _ _ hj]
  have rel (i : Fin k) (j : Fin b) (u : Fin a) :
      (∑ t : Fin n, G i t * E t j u) = 0 := by
    by_cases hj : j ∈ Set.range ib
    · obtain ⟨v,rfl⟩ := hj
      by_cases hu : u ∈ Set.range ia
      · obtain ⟨w,rfl⟩ := hu
        simpa only [cell] using hr i v w
      · simp [offA _ _ _ hu]
    · simp [offB _ _ hj]
  intro t
  funext j i
  have h := congrFun (congrFun (good E ann rel t) (ib j)) (ia i)
  simpa only [cell,Pi.zero_apply] using h

/-- Dominance in all four geometric and relation parameters. -/
theorem partDominatesAxes2039 {a b a' b' r r' q q' k k' : ℕ}
    (ha : a'≤a) (hb : b'≤b) (hr : r≤r') (hq : q'≤q) (hk : k≤k')
    (room : q'+k'≤r') (p : Part a b r (q+k) k) : Part a' b' r' (q'+k') k' :=
  partDominates2039 hr hq hk room (partMonoAxes2039 ha hb p)

#print axioms partMonoAxes2039
#print axioms partDominatesAxes2039
end
end FACombo
