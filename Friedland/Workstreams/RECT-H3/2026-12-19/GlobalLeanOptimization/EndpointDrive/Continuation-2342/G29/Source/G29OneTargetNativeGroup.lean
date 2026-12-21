import G29OneTargetAllocationFacts
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

namespace RectangularH3.G29OneTarget

def localLabels2342 (G : Group) := List.range' G.start G.coords.size

theorem roster_label_exists2342 (i : Fin 25) (u : Fin (M i.val)) :
    ∃ G : Group, G ∈ roster[i.val]!.toList ∧ u.val ∈ localLabels2342 G := by
  have h : u.val ∈ List.range (M i.val) := List.mem_range.mpr u.isLt
  rw [← donor_labels i, List.mem_flatMap] at h
  exact h

theorem roster_label_unique2342 (i : Fin 25) {u : Nat}
    {G H : Group} (hG : G ∈ roster[i.val]!.toList) (hH : H ∈ roster[i.val]!.toList)
    (h1 : u ∈ localLabels2342 G) (h2 : u ∈ localLabels2342 H) : G=H := by
  classical
  have hn : ((roster[i.val]!.toList).flatMap localLabels2342).Nodup := by
    show ((roster[i.val]!.toList).flatMap fun G => List.range' G.start G.coords.size).Nodup
    rw [donor_labels i]
    exact List.nodup_range
  have hh : (roster[i.val]!.toList).Pairwise (fun a b => List.Disjoint (localLabels2342 a) (localLabels2342 b)) :=
    (List.nodup_flatMap.mp hn).2
  let sym : Std.Symm (fun a b => List.Disjoint (localLabels2342 a) (localLabels2342 b)) :=
    ⟨fun _ _ h {_} ha hb => h hb ha⟩
  by_contra hd
  exact (@List.Pairwise.forall _ _ _ sym hh _ hG _ hH hd) h1 h2

noncomputable def rosterGroup2342 (i : Fin 25) (u : Fin (M i.val)) : Group :=
  Classical.choose (roster_label_exists2342 i u)

theorem rosterGroup_spec2342 (i : Fin 25) (u : Fin (M i.val)) :
    rosterGroup2342 i u ∈ roster[i.val]!.toList ∧ u.val ∈ localLabels2342 (rosterGroup2342 i u) :=
  Classical.choose_spec (roster_label_exists2342 i u)

theorem roster_keys_nodup2342 (i : Fin 25) :
    ((roster[i.val]!.toList).map Group.receiver).Nodup := by
  have h : ∀ g : Fin 25, ((roster[g.val]!.toList).map Group.receiver).Nodup := by decide +kernel
  exact h i

/-- Native offset groups read from the same original 60-group roster. The
group key is the true recipient, with no synthetic labels or reindexing. -/
noncomputable def nativeGroup2342 (i : Fin 25) (u : Fin (M i.val)) : Fin 25 :=
  ⟨(rosterGroup2342 i u).receiver,
    (group_legal i _ (Array.mem_toList_iff.mp (rosterGroup_spec2342 i u).1)).1.1⟩

theorem native_group_iff2342 (i : Fin 25) (u j : Fin (M i.val)) :
    nativeGroup2342 i j = nativeGroup2342 i u ↔
      j.val ∈ localLabels2342 (rosterGroup2342 i u) := by
  constructor
  · intro h
    have hh : rosterGroup2342 i j = rosterGroup2342 i u :=
      List.inj_on_of_nodup_map (roster_keys_nodup2342 i)
        (rosterGroup_spec2342 i j).1 (rosterGroup_spec2342 i u).1 (congrArg Fin.val h)
    rw [←hh]
    exact (rosterGroup_spec2342 i j).2
  · intro hj
    apply Fin.ext
    exact congrArg Group.receiver (roster_label_unique2342 i
      (rosterGroup_spec2342 i j).1 (rosterGroup_spec2342 i u).1
      (rosterGroup_spec2342 i j).2 hj)

theorem native_group_literal2342 (i : Fin 25) (u : Fin (M i.val))
    (G : Group) (hG : G ∈ roster[i.val]!.toList) (hu : u.val ∈ localLabels2342 G) :
    (nativeGroup2342 i u).val = G.receiver := by
  exact congrArg Group.receiver (roster_label_unique2342 i
    (rosterGroup_spec2342 i u).1 hG (rosterGroup_spec2342 i u).2 hu)

#print axioms native_group_iff2342
#print axioms native_group_literal2342
end RectangularH3.G29OneTarget
