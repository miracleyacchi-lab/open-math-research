import EchoForestBundle40

/-! Small true-prefix extensions permit independent kernel reductions
while preserving the exact full scan required by the ticket. -/
namespace RectangularH3.Wide29.Forest39.Raster.Bundle

theorem extend {a n : Nat} {P : Nat → Prop} [DecidablePred P]
    (d : Nat) (h : a+d=n) (lo : run a P=true)
    (hi : run d (fun i => P (a+i))=true) :
    run n P=true := by
  apply all_true
  intro i hi'
  by_cases k : i<a
  · exact read lo ⟨i,k⟩
  have t : P (a+(i-a)) := read hi ⟨i-a,by omega⟩
  rwa [Nat.add_sub_of_le (by omega : a≤i)] at t

#print axioms extend
end RectangularH3.Wide29.Forest39.Raster.Bundle

