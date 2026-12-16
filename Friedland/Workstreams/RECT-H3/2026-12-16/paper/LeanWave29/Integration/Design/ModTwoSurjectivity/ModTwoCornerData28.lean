import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation

namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
open scoped BigOperators

def Pa : Fin 5 → Fin 5 → ℤ := ![![1,1,1,1,0],![1,1,0,0,1],![1,0,1,1,1],![1,0,0,1,0],![1,1,1,1,1]]
def Pb : Fin 5 → Fin 5 → ℤ := ![![0,0,1,1,1],![0,1,0,1,0],![1,1,1,0,1],![0,0,1,1,1],![1,0,0,0,1]]
def arc : Fin 14 → Fin 5 × Fin 5 := ![(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,0),(4,1),(4,2),(4,3)]
def ownerForm (i j : Fin 5) (s : ℕ) : ℤ :=
  match s with
  | 0 => (i.val : ℤ)*j.val
  | 1 => -((i.val : ℤ)+j.val)
  | _ => 1
def productIndex (j : Fin 15) : Fin 5 := ⟨j.val/3,by omega⟩

/-- Coefficients of the projected actual corner products. Mode zero adds
a dummy 15th equation; modes one and two attach one exterior limb. -/
def coefficients (mode : Fin 3) (i j : Fin 15) : ℤ :=
  let k := productIndex j
  let z := j.val%3
  if h : i.val<14 then
    let (a,b) := arc ⟨i.val,h⟩
    Pa k a * Pb k b * ownerForm a b z
  else if mode=0 then if j.val=14 then 1 else 0
  else if k≠0 then 0
  else if mode=1 then (Pa k 0-Pa k 4)*ownerForm 0 4 z
  else (Pb k 0-Pb k 3)*ownerForm 0 3 z

def ExactCertificate (mode : Fin 3) (scale : ℤ) (adapter : Fin 15 → Fin 15 → ℤ) : Prop :=
  ∀ i j, (∑ k : Fin 15, coefficients mode i k * adapter k j)
    = if i=j then scale else 0

end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
