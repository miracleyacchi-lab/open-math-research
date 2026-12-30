import ClaudeSplit1267
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Reduction980 RectangularH3.Reduction980.ClaudeSplit
example (S : Scope) : secondPort1113 (after1267 S) ↔
    secondPort1113 (part (fun a _ => a = 5) (after1267 S)) ∧
    secondPort1113 (part (fun a _ => a = 6) (after1267 S)) ∧
    secondPort1113 (part (fun a _ => a = 7) (after1267 S)) ∧
    secondPort1113 (part (fun a _ => 8 ≤ a ∧ a ≤ 13) (after1267 S)) ∧
    secondPort1113 (part (fun a _ => 14 ≤ a) (after1267 S)) := split S
#print axioms split
#print axioms splitB
