import SmallModGrid

/-! Serialized certificates for the two-stage quotient of the literal
tangent over ZMod 5. Indices are row-major products and left/right sums. -/
namespace RectangularH3.GF5
open Matrix

abbrev F := ZMod 5
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) F

def flatCols {m n k : ℕ} (A : Mat m n) (B : Mat m k) : Mat m (n+k) :=
  Matrix.of fun i j => (finSumFinEquiv.symm j).elim (A i) (B i)

def radial {a b r : ℕ} (X : Mat r a) (Y : Mat r b) : Mat (a*b) r :=
  Matrix.of fun q t => X t (finProdFinEquiv.symm q).1 * Y t (finProdFinEquiv.symm q).2

def arm {a b r : ℕ} (X : Mat r a) (Y : Mat r b) (t : Fin r) : Mat (a*b) (a+b) :=
  Matrix.of fun q s =>
    let (i,j) := finProdFinEquiv.symm q
    (finSumFinEquiv.symm s).elim (fun l => if l=i then Y t j else 0)
      (fun l => if l=j then X t i else 0)

def donor {a b c r d e : ℕ} (Z : Mat d c) (H : Fin c → Mat 2 e)
    (G : Fin r → Mat e (a+b)) (tag : Fin c ⊕ Fin d ≃ Fin r) :
    Mat (c*2) (d*(a+b)) :=
  Matrix.of fun i j =>
    let (k,h) := finProdFinEquiv.symm i
    let (t,l) := finProdFinEquiv.symm j
    Z t k * (H k * G (tag (.inr t))) h l

def third {c r d : ℕ} (Z : Mat d c) (tag : Fin c ⊕ Fin d ≃ Fin r) :
    Mat r c := fun t k =>
  (tag.symm t).elim (fun i => if i=k then 1 else 0) (fun j => Z j k)

structure Data (a b c r d e : ℕ) where
  tag : Fin c ⊕ Fin d ≃ Fin r
  X : Mat r a
  Y : Mat r b
  Z : Mat d c
  Q : Mat e (a*b)
  S : Mat (a*b) e
  B : Mat (r+e) (a*b)
  G : Fin r → Mat e (a+b)
  H : Fin c → Mat 2 e
  Sown : Fin c → Mat e 2
  Bown : Fin c → Mat (a+b+2) e
  Donor : Mat (c*2) (d*(a+b))
  Bdonor : Mat (d*(a+b)) (c*2)

structure Valid {a b c r d e : ℕ} (D : Data a b c r d e) : Prop where
  hG : ∀ t, D.Q * arm D.X D.Y t = D.G t
  hQR : D.Q * radial D.X D.Y = 0
  hQS : D.Q * D.S = 1
  hRad : flatCols (radial D.X D.Y) D.S * D.B = 1
  hHG : ∀ k, D.H k * D.G (D.tag (.inl k)) = 0
  hHS : ∀ k, D.H k * D.Sown k = 1
  hOwn : ∀ k, flatCols (D.G (D.tag (.inl k))) (D.Sown k) * D.Bown k = 1
  hDonor : D.Donor = donor D.Z D.H D.G D.tag
  hD : D.Donor * D.Bdonor = 1

end RectangularH3.GF5
