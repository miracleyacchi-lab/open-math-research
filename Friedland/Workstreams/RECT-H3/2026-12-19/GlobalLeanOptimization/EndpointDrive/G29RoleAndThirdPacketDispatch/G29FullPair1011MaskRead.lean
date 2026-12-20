import G29FullPair1011Support
namespace RectangularH3.External.G29.FullPair1011

theorem retainedX_test :
    ∀ (s : Fin 2) (i : Fin 25), (retainedX s).testBit i.val =
      decide (i.val<9*s.val ∨ (9*s.val+9 ≤ i.val)) := by decide +kernel

theorem retainedY_test :
    ∀ (s : Fin 2) (i : Fin 47), (retainedY s).testBit i.val =
      decide (i.val<9*s.val ∨ (9*s.val+9 ≤ i.val)) := by decide +kernel

theorem test_eq_of_and_eq_pow {mask retained u v : Nat}
    (h : (mask &&& retained)=2^u) (hv : retained.testBit v=true) :
    mask.testBit v = decide (u=v) := by
  have hh := congrArg (fun m : Nat => m.testBit v) h
  simpa [Nat.testBit_two_pow,hv] using hh

#print axioms retainedX_test
#print axioms retainedY_test
#print axioms test_eq_of_and_eq_pow
end RectangularH3.External.G29.FullPair1011
