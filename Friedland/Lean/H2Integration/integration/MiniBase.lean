import Rows1009
namespace ResearchVerification.Friedland.SquareH2.MiniCell
open Matrix _root_.Friedland.Word.Multiplication
variable {G A B : Type} [Fintype G] [Fintype A] [Fintype B]
  [DecidableEq G] [DecidableEq A] [DecidableEq B]

abbrev CellCol (G A B : Type) := A ⊕ ((G × B) ⊕ (G × B))
def cellMatrix {K : Type} [CommSemiring K] (o : G)
    (xr xc : G → A → K) (y z : G → B → K) :
    Matrix (A × B × B) (CellCol G A B) K :=
  fun q c => match c with
    | .inl i => if i=q.1 then y o q.2.1*z o q.2.2 else 0
    | .inr (.inl (t,j)) => if j=q.2.1 then xc t q.1*z t q.2.2 else 0
    | .inr (.inr (t,k)) => if k=q.2.2 then xr t q.1*y t q.2.1 else 0

def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℕ) (i : Fin n) :=
  Direct.ok (A.map (Int.castRingHom (ZMod 1009))) x i

end ResearchVerification.Friedland.SquareH2.MiniCell
