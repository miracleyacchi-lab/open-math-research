import PacketStarStack
import PacketStarCorrection
import PacketAssembly

/-!
# A shared open in raw middle and third labels

Every local rank witness is converted to a polynomial rank condition on
the *same* raw variables. At the common point the corrected coefficients
still lie in the donor/full kernel, not merely in its limiting fibre.
-/
namespace RectangularH3.Packet.Star
open Matrix MvPolynomial Bin

noncomputable section
variable {m r n b c : ℕ}

structure Groups (m r : ℕ) where
  src : Fin m → Fin r
  full : Fin m → Fin r
  part : Fin m → Fin r

abbrev Key (m r n b c : ℕ) :=
  Fin r ⊕ (Fin m × Fin c) ⊕ (Two m × Fin b) ⊕ Fin n × Fin m

variable (G : Groups m r) (t : Fin m → ℂ) (u : ℕ)

def signal (W : Matrix (Two m) (Fin n) ℂ) (y : ListOf r b) (j : Fin n) (i : Fin m) :
    Coords b := fun p => ∑ l, W (.inl l) j * dd (t l) (t i) u * y (G.src l) p

def rows (W : Matrix (Two m) (Fin n) ℂ) (y : ListOf r b) (z : ListOf r c) :
    Key m r n b c → Flat b c :=
  Sum.elim (fun i => pair (y i) (z i))
    (Sum.elim (fun h => pair (y (G.part h.1)) (axis h.2))
    (Sum.elim (fun h => pair (axis h.2) (z (Sum.elim G.part G.full h.1)))
      (fun h => pair (signal G t u W y h.1 h.2) (z (G.src h.2)))))

def starMat (W : Matrix (Two m) (Fin n) ℂ) (y : ListOf r b) (z : ListOf r c) :
    Matrix (Fin b × Fin c) (Key m r n b c) ℂ := Matrix.of fun p j => rows G t u W y z j p

def starPoly (W : Matrix (Two m) (Fin n) (MvPolynomial (Raw r b c) ℂ)) :
    Matrix (Fin b × Fin c) (Key m r n b c) (MvPolynomial (Raw r b c) ℂ) :=
  Matrix.of fun p => Sum.elim (fun i => X (i,.inl p.1) * X (i,.inr p.2))
    (Sum.elim (fun h => X (G.part h.1,.inl p.1) * C (axis h.2 p.2))
    (Sum.elim (fun h => C (axis h.2 p.1) * X (Sum.elim G.part G.full h.1,.inr p.2))
      (fun h => (∑ l, W (.inl l) h.1 * C (dd (t l) (t h.2) u) *
        X (G.src l,.inl p.1)) * X (G.src h.2,.inr p.2))))

theorem eval_star (W : Matrix (Two m) (Fin n) (MvPolynomial (Raw r b c) ℂ))
    (w : Raw r b c → ℂ) :
    (starPoly G t u W).map (eval w) = starMat G t u (W.map (eval w)) (rawY w) (rawZ w) := by
  ext p j
  rcases j with j|j|j|j <;>
    simp [starPoly,Matrix.map_apply,starMat,rows,signal,pair,rawY,rawZ]

def Ready (n : ℕ) (y : ListOf r b) (z : ListOf r c) : Prop :=
  ∃ W : Matrix (Two m) (Fin n) ℂ, pile G.src G.full y * W = 0 ∧
    Function.Surjective (starMat G t u W y z).mulVec

theorem star_chart (W : Matrix (Two m) (Fin n) ℂ) (y : ListOf r b) (z : ListOf r c)
    (hd : Function.Surjective (pile G.src G.full y).mulVec)
    (hw : pile G.src G.full y * W = 0)
    (hr : Function.Surjective (starMat G t u W y z).mulVec) :
    Chart (fun w : Raw r b c → ℂ => Ready G t u n (rawY w) (rawZ w)) := by
  let D : Matrix (Fin b) (Two m) (MvPolynomial (Raw r b c) ℂ) :=
    pile G.src G.full (fun i p => X (i,.inl p))
  have de (w : Raw r b c → ℂ) : D.map (eval w) = pile G.src G.full (rawY w) := by
    ext; simp [D,pile,Matrix.map_apply,rawY]
  let w₀ := RectangularH3.Packet.pack y z
  have de₀ : D.map (eval w₀) = pile G.src G.full y := de w₀
  obtain ⟨U,hU,hU₀⟩ := polynomial_fix D w₀ W (by rwa [de₀]) (by rwa [de₀])
  have h₀ : Function.Surjective ((starPoly G t u U).map (eval w₀)).mulVec := by
    rw [eval_star,hU₀]
    exact hr
  refine (chart_surjective _ _ h₀).mono fun w h => ⟨U.map (eval w),?_,?_⟩
  · rw [← de,← Matrix.map_mul,hU]
    ext; simp
  rwa [eval_star] at h

end
#print axioms star_chart
end RectangularH3.Packet.Star
