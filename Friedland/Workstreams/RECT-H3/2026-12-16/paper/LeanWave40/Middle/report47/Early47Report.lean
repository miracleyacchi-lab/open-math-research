import Early47Wing

/-! No evaluation in this module is used as a mathematical hypothesis. -/
namespace RectangularH3.Middle47

def reportAll : IO Unit := do
  for i in List.range 12 do
    for (a,b,n,d) in report (i+13) do
      IO.println s!"({a}, {b}, {n}, {d})"

#eval reportAll
#print axioms omitted_grid
end RectangularH3.Middle47
