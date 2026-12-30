import Lean.Environment
open Lean
def main (args : List String) : IO Unit := do
  let [p] := args | throw (IO.userError "one accepted raw object")
  let (d,_r) ← readModuleData ⟨p⟩
  for ci in d.constants do
    let n := ci.name.toString
    if n.startsWith "RectangularH3.Backwards107.YearEnd.TwoLite40." ||
       n == "RectangularH3.Checked42.sharedPay" ||
       n == "RectangularH3.Reduction980.done1161" ||
       n == "RectangularH3.Reduction980.extra1160" ||
       n == "RectangularH3.Reduction980.wide1161" then
      IO.println s!"DECL {n}\nTYPE {ci.type}"
      if let .defnInfo v := ci then IO.println s!"VALUE {v.value}"
