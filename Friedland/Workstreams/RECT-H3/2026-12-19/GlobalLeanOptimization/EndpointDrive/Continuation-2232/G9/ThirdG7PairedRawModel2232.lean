import ThirdG7PairedSlotData2018

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] {m u v : ℕ}

structure G7PairedRawLift (d : MvPolynomial (Fin m) K) (I J : Type*) (k : ℕ) where
  D : MvPolynomial (Fin (m+k)) K
  G : Localization.Away d →+* Localization.Away D
  x : I → Localization.Away D
  y : J → Localization.Away D

def G7PairedRawLiftResult (d : MvPolynomial (Fin m) K) {k : ℕ}
    (L : G7PairedRawLift d I J k) (z : Fin m → K)
    (hd : eval z d ≠ 0) (x : I → K) (y : J → K) : Prop :=
  ∃ (t : Fin (m+k) → K) (h : eval t L.D ≠ 0),
    let f : Localization.Away L.D →ₐ[K] K := @g7PathEval K _ (m+k) L.D t h
    f ∘ L.x = x ∧ f ∘ L.y = y ∧
      ∀ w : Localization.Away d, f (L.G w) = g7PathEval d z hd w

noncomputable def g7RawPairLiftModel
    (d : MvPolynomial (Fin m) K) (N : Matrix I J (Localization.Away d))
    (r : P ↪ I) (c : P ↪ J) (X Y : P → Localization.Away d)
    (ex : {i // i ∉ Set.range r} ≃ Fin u) (ey : {j // j ∉ Set.range c} ≃ Fin v) :
    G7PairedRawLift d I J (u+v) := by
  classical
  let k := u+v
  let d' := rename (Fin.castAdd k) d
  let g : Localization.Away d →+* Localization.Away d' := g7AppendPathMap d k
  let A : Matrix I J (Localization.Away d') := N.map g
  let pVar (i : Fin k) : Localization.Away d' :=
    algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (MvPolynomial.X (Fin.natAdd m i))
  let wx (i : {i // i ∉ Set.range r}) := pVar (Fin.castAdd v (ex i))
  let wy (i : {i // i ∉ Set.range c}) := pVar (Fin.natAdd u (ey i))
  let x' := g7RationalRepresentativeFill d' (A.submatrix id c)ᵀ r (g ∘ X) wx
  let y' := g7RationalRepresentativeFill d' (A.submatrix r id) c
    ((A.submatrix r c) *ᵥ (g ∘ Y)) wy
  exact ⟨d',g,x',y'⟩

def G7RawPairAt (d : MvPolynomial (Fin m) K)
    (N : Matrix I J (Localization.Away d)) (r : P ↪ I) (c : P ↪ J)
    (X Y : P → Localization.Away d) (z : Fin m → K) (hd : eval z d ≠ 0)
    (x : I → K) (y : J → K) : Prop :=
  let f : Localization.Away d →ₐ[K] K := g7PathEval d z hd
  let M : Matrix I J K := N.map f
  f ∘ X = donorFirstCoords M c x ∧ f ∘ Y = donorSecondCoords M r c y

end RectangularH3.ThirdG9
