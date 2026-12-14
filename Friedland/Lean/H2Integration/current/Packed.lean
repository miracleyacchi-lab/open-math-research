import Binary

namespace Friedland.Binary.Wide

def selectedRow (a b c r : ℕ) (P : Array Point) (cols i : ℕ) :=
  row a b c P (((cols >>> (24*i))%16777216)%(r*(a+(b+c))))

def stateFrom (a b c r : ℕ) (P : Array Point) (s t k len op x : ℕ) : State :=
  let d := a+(b+c)
  let w := a*(b*c)
  let q := mark (row a b c P) (r*d-s*d) (s*d) t
  (x &&& (geometric w (k*len) * keep w q),op,q)

/-- Do the change of representation before specializing the matrix dimensions. -/
theorem select_packed (a b c r : ℕ) (P : Array Point) (s t k cols len op x : ℕ)
    (hs : s≤r ∧ 0<r*(a+(b+c)))
    (hg : groupRows (a*(b*c)) len (selectedRow a b c r P cols) k 0 = x)
    (hp : pass (a*(b*c)) (geometric (a*(b*c)) (k*len)) (k*len)
      (stateFrom a b c r P s t k len op x)=true) :
    selected a b c r P s t k cols len op=true := by
  subst x
  exact select a b c r P s t k cols len op hs hp

end Friedland.Binary.Wide
