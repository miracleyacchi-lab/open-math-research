import WideRecord29

namespace RectangularH3.Wide29

def middleRanges (a q p : Nat) : Bool :=
  decide (q*a < 2*p ∧ p+3*q < q*a ∧ p%q ≠ 0)

def desiredA (a q : Nat) : List Rate :=
  ((List.range (q*a)).filter (middleRanges a q)).map (fun p => (a,q,p,65))

def desired (q : Nat) : List Rate :=
  (List.range 12).flatMap (fun i => desiredA (i+13) q)

theorem desired_mem {a q p : Nat} (ha : 13≤a) (ha' : a≤24)
    (hlo : q*a<2*p) (hhi : p+3*q<q*a) (hm : p%q ≠ 0) :
    (a,q,p,65) ∈ desired q := by
  apply List.mem_flatMap.mpr
  refine ⟨a-13,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel ha]
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    by simp [middleRanges,hlo,hhi,hm]⟩,rfl⟩

theorem hit_record {a q p : Nat} (rows : Records (desired q)) (ha : 13≤a) (ha' : a≤24)
    (hlo : q*a<2*p) (hhi : p+3*q<q*a) (hm : p%q ≠ 0) :
    Record a q p 65 :=
  rows.one (desired_mem ha ha' hlo hhi hm)

#print axioms desired_mem
#print axioms hit_record
end RectangularH3.Wide29
