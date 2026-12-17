import SecondRadialPivots147
import SecondFreeBasis144

namespace RectangularH3.Second.Radial147
open Matrix

def freeCol : Fin 44 ↪ Fin 286 where
  toFun i := ⟨242+i.val, by have hi := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 242+i.val = 242+j.val at h'
    omega

theorem free_mem_iff (j : Fin 286) :
    j ∈ Finset.univ.map freeCol ↔ 242 ≤ j.val := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change 242 ≤ 242+i.val
    omega
  · intro h
    have hj := j.isLt
    apply Finset.mem_map.mpr
    refine ⟨⟨j.val-242, by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
    change 242+(j.val-242)=j.val
    omega

def pivotRow (i : Fin 286) : Fin 242 := pivotPerm ⟨i.val % 242,Nat.mod_lt _ (by decide)⟩

@[simp] theorem pivotRow_prefix (i : Fin 242) : pivotRow (pivotCol i) = pivotPerm i :=
  congrArg pivotPerm (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private theorem nonfree_prefix (j : Fin 286) (h : j ∉ Finset.univ.map freeCol) :
    ∃ i : Fin 242, pivotCol i = j := by
  have hj : j.val < 242 := by
    by_contra! e
    exact h ((free_mem_iff j).mpr e)
  exact ⟨⟨j.val,hj⟩,Fin.ext rfl⟩

def prefixOK (N : PackedMat 242 286 (ZMod 1009)) : Bool :=
  (List.finRange 242).all (fun i =>
    (List.finRange 242).all (fun j =>
      decide (packedView N (pivotPerm i) (pivotCol j) = if j=i then 1 else 0)))

/-- A positive packed identity test of the pivot prefix supplies exactly the
hypothesis needed to read a spanning family from the other 44 columns. -/
theorem rows_of_check (N : PackedMat 242 286 (ZMod 1009)) (h : prefixOK N = true) :
    ∀ j k, j ∉ Finset.univ.map freeCol → k ∉ Finset.univ.map freeCol →
      packedView N (pivotRow j) k = if k=j then 1 else 0 := by
  intro j k hj hk
  obtain ⟨u,rfl⟩ := nonfree_prefix j hj
  obtain ⟨v,rfl⟩ := nonfree_prefix k hk
  unfold prefixOK at h
  have h1 := List.all_eq_true.mp h u (List.mem_finRange u)
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 v (List.mem_finRange v))
  have eq : pivotCol v = pivotCol u ↔ v=u := by
    constructor
    · intro he
      have vEq := congrArg (fun z : Fin 286 => z.val) he
      change v.val = u.val at vEq
      exact Fin.ext vEq
    · rintro rfl
      rfl
  simpa only [pivotRow_prefix,eq] using h2

#print axioms free_mem_iff
#print axioms rows_of_check
end RectangularH3.Second.Radial147
