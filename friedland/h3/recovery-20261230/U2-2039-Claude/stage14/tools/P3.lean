import ClaudeLarge811
open RectangularH3
def anyV (a b c : Nat) : Option (Nat × Nat) := Id.run do
  for j in [2:a] do
    for t in [0:j+1] do
      if Upper.Ridge.WideV24.acceptsV a b c j t then return some (j,t)
  return none
def rowsT : List (Nat×Nat×Nat) := [(100,100,8156),(100,100,9054),(60,60,2587),(60,60,3149),(39,86,2591),(39,86,2722),(100,169,14527),(12,63,495),(12,40,151)]
#eval rowsT.map fun (a,b,c) => ((a,b,c), anyV a b c)
