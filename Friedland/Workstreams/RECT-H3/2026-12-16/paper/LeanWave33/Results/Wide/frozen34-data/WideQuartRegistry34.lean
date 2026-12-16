import WideQuart34P0
import WideQuart34P1

namespace RectangularH3.Wide29.Q4
set_option maxHeartbeats 10000000
set_option maxRecDepth 64000

def wantedA (a : Nat) : List (Nat × Nat) :=
  ((List.range (4*a)).filter (fun p =>
    decide (4*a<2*p ∧ p+12<4*a ∧ p%2≠0))).map (fun p => (a,p))

def wanted : List (Nat × Nat) := (List.range 12).flatMap (fun i => wantedA (i+13))

theorem listed : wanted = (WideQuart34P1Keys ++ WideQuart34P0Keys).reverse := by
  decide +kernel

theorem card : wanted.length=150 := by decide +kernel

theorem pair_of_bounds {a p : Nat} (ha : 13≤a) (ha' : a≤24)
    (hl : 4*a<2*p) (hu : p+12<4*a) (hp : p%2≠0) : Pair a p := by
  have h : (a,p) ∈ wanted := by
    apply List.mem_flatMap.mpr
    refine ⟨a-13,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel ha]
    apply List.mem_map.mpr
    exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simp [hl,hu,hp]⟩,rfl⟩
  rw [listed,List.mem_reverse,List.mem_append] at h
  exact h.elim WideQuart34P1Proof.one WideQuart34P0Proof.one

#print axioms card
#print axioms pair_of_bounds
end RectangularH3.Wide29.Q4
