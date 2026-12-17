import ThirdUnified109
import ThirdRunCount107
import ThirdSupplementDisjoint108

/-! Optional certificate-size audit. Not imported into the submission
route. No 7,995-mask evaluation or expansion of the old list is used. -/
namespace RectangularH3.EarlyTransport46.ThirdSegment107
open Backwards107

def supplementPairs109 : List (Nat × Nat) :=
  extraRows.flatMap fun e => pairs e.extent

private theorem supplementary_good109 :
    extraRows.all (fun e => decide (Good e.extent)) = true := by
  decide +kernel

theorem supplement_pairs_iff109 {a b : Nat} :
    (a,b) ∈ supplementPairs109 ↔ supplementHit a b = true := by
  unfold supplementPairs109 supplementHit
  rw [List.mem_flatMap, List.any_eq_true]
  exact exists_congr fun e => and_congr_right fun h =>
    (hit_iff_pairs (of_decide_eq_true (List.all_eq_true.mp supplementary_good109 e h))).symm

private theorem supplement_length109 : supplementPairs109.length = 95 := by
  unfold supplementPairs109
  rw [List.length_flatMap]
  simp only [pairs,List.length_map,List.length_range',Supplemental.extent]
  exact extra_width_count.2

/-- Only the 95 small arithmetic keys are checked here, not witness
matrices. Every GridSpan is the already-proved shared interval theorem. -/
private theorem supplement_nodup109 : supplementPairs109.Nodup := by
  decide +kernel

def jointPairs109 : List (Nat × Nat) := [(9,9),(19,22),(20,20),(24,24)]

theorem joint_pairs_iff109 {a b : Nat} :
    (a,b) ∈ jointPairs109 ↔ JointHit108 a b := by
  simp [jointPairs109,JointHit108,WingJointKeys108,Prod.mk.injEq]

/-- All four old widths are outside *both* compact certificates. -/
theorem joint_disjoint_compact109 {a b : Nat} (h : JointHit108 a b) :
    extendsCatalog a b = false := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals decide +kernel

def compactPairs109 : List (Nat × Nat) :=
  runs.flatMap pairs ++ supplementPairs109

theorem compact_pairs_iff109 {a b : Nat} :
    (a,b) ∈ compactPairs109 ↔ extendsCatalog a b = true := by
  simp only [compactPairs109,List.mem_append,catalog_7995.2.2,
    supplement_pairs_iff109,extendsCatalog,Bool.or_eq_true]

def unifiedPairs109 : List (Nat × Nat) := compactPairs109 ++ jointPairs109

theorem unified_pairs_iff109 {a b : Nat} :
    (a,b) ∈ unifiedPairs109 ↔ ThirdUnifiedHit109 a b := by
  simp only [unifiedPairs109,List.mem_append,compact_pairs_iff109,joint_pairs_iff109,
    ThirdUnifiedHit109,CompactHit108]

private theorem compact_nodup109 : compactPairs109.Nodup := by
  apply catalog_7995.2.1.append supplement_nodup109
  rintro ⟨a,b⟩ h₀ h₁
  have ht := (catalog_7995.2.2 a b).mp h₀
  rw [supplement_disjoint (supplement_pairs_iff109.mp h₁)] at ht
  contradiction

/-- Exactly 8,094 distinct pairs, with membership equivalent to the
actual route's coverage predicate. Faces already proved by unrelated
historical theorems are not counted as new mathematical work. -/
theorem unified_distinct_8094109 :
    unifiedPairs109.length = 8094 ∧ unifiedPairs109.Nodup ∧
    ∀ a b : Nat, (a,b) ∈ unifiedPairs109 ↔ ThirdUnifiedHit109 a b := by
  refine ⟨?_,?_,fun _ _ => unified_pairs_iff109⟩
  · simp [unifiedPairs109,compactPairs109,jointPairs109,catalog_7995.1,supplement_length109]
  · have hj : jointPairs109.Nodup := by decide +kernel
    apply compact_nodup109.append hj
    rintro ⟨a,b⟩ h₀ h₁
    have ht := compact_pairs_iff109.mp h₀
    rw [joint_disjoint_compact109 (joint_pairs_iff109.mp h₁)] at ht
    contradiction

#print axioms supplement_pairs_iff109
#print axioms joint_disjoint_compact109
#print axioms unified_distinct_8094109
end RectangularH3.EarlyTransport46.ThirdSegment107
