import ResearchVerification.Friedland.SatelliteCrossCertificates

/-! The reversal of a rectangular cross tile is just the interchange
of its two long axes, including both actual variation families and
both probe factors. No new finite witness is necessary. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation

open Matrix SatelliteCrossCertificates

variable {b c r s e l : ℕ}

def reverse (D : Data b c r s e) : Data c b s r e :=
  ⟨D.sx,D.sz,D.rx,D.ry,D.pz,D.py⟩

def rowSwap (b c : ℕ) : Row c b ≃ Row b c :=
  (Equiv.refl (Fin 3)).prodCongr (Equiv.prodComm (Fin c) (Fin b))

def colSwap (b c r s e : ℕ) : Col c b s r e ≃ Col b c r s e where
  toFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  invFun
    | .inl u => .inr (.inl u)
    | .inr (.inl u) => .inl u
    | .inr (.inr u) => .inr (.inr u)
  left_inv := by rintro (u|u|u) <;> rfl
  right_inv := by rintro (u|u|u) <;> rfl

theorem matrix_reverse (D : Data b c r s e) :
    matrix (reverse D)=(matrix D).submatrix (rowSwap b c) (colSwap b c r s e) := by
  ext q u
  rcases q with ⟨i,j,k⟩
  rcases u with ⟨p,l⟩|⟨p,l⟩|⟨p,l⟩
  · rfl
  · rfl
  · change (if l=i then entry D.pz c p.val j.val*entry D.py b p.val k.val else 0)=
      (if l=i then entry D.py b p.val k.val*entry D.pz c p.val j.val else 0)
    split_ifs <;> ring

theorem prefix_reverse (D : Data b c r s e) (l : ℕ) :
    prefixData (reverse D) l=reverse (prefixData D l) := rfl

theorem rank_reverse (D : Data b c r s e) (l : ℕ) :
    ((matrix (prefixData (reverse D) l)).map (Int.castRingHom ℂ)).rank=
      ((matrix (prefixData D l)).map (Int.castRingHom ℂ)).rank := by
  rw [prefix_reverse,matrix_reverse]
  change (((matrix (prefixData D l)).map (Int.castRingHom ℂ)).submatrix
    (rowSwap b c) (colSwap b c r s l)).rank=_
  exact Matrix.rank_submatrix _ _ _

#print axioms matrix_reverse
#print axioms rank_reverse

end ResearchVerification.Friedland.SquareH2.SatelliteCrossOrientation
