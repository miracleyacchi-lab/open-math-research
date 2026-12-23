import Mathlib.Lean.Meta.RefinedDiscrTree.Initialize
open Lean.Meta.RefinedDiscrTree in
#eval ((Lean.Meta.RefinedDiscrTree.insert (default : Lean.Meta.RefinedDiscrTree Nat) Lean.Meta.RefinedDiscrTree.Key.star (default, 7)).tries.size)
theorem refinedTreeNativeDiagnostic0853 : True := True.intro
#print axioms refinedTreeNativeDiagnostic0853
