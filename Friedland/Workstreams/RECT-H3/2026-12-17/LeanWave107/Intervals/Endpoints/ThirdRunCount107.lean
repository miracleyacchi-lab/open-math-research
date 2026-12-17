import ThirdRunGrid107
import Mathlib.Data.List.Nodup

/-! Audit-only. Prove the number of distinct parameter pairs without
evaluating the expanded list or enumerating any per-width witness. -/
namespace RectangularH3.EarlyTransport46.ThirdSegment107

def Good (g : Run) := g.p ≤ 1 ∧ 1 ≤ g.l ∧ g.l ≤ g.u
def Earlier (g h : Run) : Prop :=
  Good g ∧ Good h ∧ (g.a < h.a ∨ (g.a = h.a ∧
    (g.p < h.p ∨ (g.p = h.p ∧ g.u < h.l))))

instance (g : Run) : Decidable (Good g) := by unfold Good; infer_instance
instance (g h : Run) : Decidable (Earlier g h) := by unfold Earlier; infer_instance

def inOrder : List Run → Bool
  | [] => true
  | g :: gs =>
    (match gs.head? with
     | none => true
     | some h => decide (Earlier g h)) && inOrder gs

private theorem earlier_trans {g h i : Run} (a : Earlier g h) (b : Earlier h i) :
    Earlier g i := by
  refine ⟨a.1,b.2.1,?_⟩
  have h₁ := a.2.2
  have h₂ := b.2.2
  have h₃ := b.1.2.2
  omega

private theorem pairwise_of_order {ls : List Run} (h : inOrder ls = true) :
    List.Pairwise Earlier ls := by
  induction ls with
  | nil => exact .nil
  | cons g gs ih =>
    rw [inOrder,Bool.and_eq_true] at h
    have ht := ih h.2
    refine List.pairwise_cons.mpr ⟨?_,ht⟩
    cases gs with
    | nil => simp
    | cons g' ls =>
      have he : Earlier g g' := of_decide_eq_true h.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact he
      · exact earlier_trans he ((List.pairwise_cons.mp ht).1 x hx)

private theorem ordered : inOrder runs = true := by decide +kernel
private theorem all_good : runs.all (fun g => decide (Good g)) = true := by decide +kernel
private theorem good (g : Run) (h : g ∈ runs) : Good g :=
  of_decide_eq_true (List.all_eq_true.mp all_good g h)

def pairs (g : Run) : List (ℕ × ℕ) :=
  (List.range' g.l (g.u+1-g.l)).map (fun m => (g.a,2*m-g.p))

theorem hit_iff_pairs {g : Run} (hg : Good g) {a b : ℕ} :
    hit a b g = true ↔ (a,b) ∈ pairs g := by
  simp only [hit,decide_eq_true_eq,pairs,List.mem_map,List.mem_range'_1,Prod.mk.injEq]
  obtain ⟨hp,hl,hu⟩ := hg
  constructor
  · rintro ⟨ha,hp',hl',hu'⟩
    exact ⟨(b+1)/2,⟨hl',by omega⟩,ha,by omega⟩
  · rintro ⟨m,⟨h₀,h₁⟩,ha,hb⟩
    exact ⟨ha,by omega,by omega,by omega⟩

private theorem pairs_nodup (g : Run) (hg : Good g) : (pairs g).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_range' 1)
  intro m hm n hn h
  simp only [List.mem_range'_1] at hm hn
  have he : 2*m-g.p=2*n-g.p := congrArg Prod.snd h
  obtain ⟨hp,hl,_⟩ := hg
  omega

private theorem pairs_separate {g h : Run} (he : Earlier g h) :
    List.Disjoint (pairs g) (pairs h) := by
  rintro ⟨a,b⟩ hg hh
  rw [←hit_iff_pairs he.1] at hg
  rw [←hit_iff_pairs he.2.1] at hh
  simp only [hit,decide_eq_true_eq] at hg hh
  have hor := he.2.2
  omega

/-- The explicit catalog has exactly 7,995 distinct pairs of dimensions.
The list in the statement is symbolic, not executed by the proof. -/
theorem catalog_7995 :
    (runs.flatMap pairs).length=7995 ∧ (runs.flatMap pairs).Nodup ∧
    ∀ a b : ℕ, (a,b) ∈ runs.flatMap pairs ↔ covers a b=true := by
  refine ⟨?_,?_,?_⟩
  · rw [List.length_flatMap]
    simp only [pairs,List.length_map,List.length_range']
    exact run_counts.2.2
  · apply List.nodup_flatMap.mpr
    exact ⟨fun g h => pairs_nodup g (good g h),
      (pairwise_of_order ordered).imp (fun he => pairs_separate he)⟩
  · intro a b
    rw [List.mem_flatMap,covers,List.any_eq_true]
    exact exists_congr fun g => and_congr_right fun hg => (hit_iff_pairs (good g hg)).symm

#print axioms catalog_7995
end RectangularH3.EarlyTransport46.ThirdSegment107
