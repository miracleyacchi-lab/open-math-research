import PacketMultiPile
import PacketStarChart

/-!
# Simultaneously on the full-stack locus and the restricted transfer locus

Each evaluation has its own corrected matrix Wᵢ. All matrices are
polynomials in the same raw middle labels, and each full stack remains
surjective to isolate the incoming full axes in the global realization.
-/
namespace RectangularH3.Packet.Multi
open Matrix MvPolynomial Bin RectangularH3.Packet.Star

noncomputable section
variable {m d r n b c : ℕ}

abbrev Head (m d : ℕ) := Fin m ⊕ (Fin d × Fin m)
abbrev Token (m d r n b c : ℕ) :=
  Fin r ⊕ (Fin m × Fin c) ⊕ (Head m d × Fin b) ⊕ Fin n × Fin m

variable (G : Family m d r) (t : Fin m → ℂ) (u : ℕ)

def Family.head : Head m d → Fin r := Sum.elim G.part (fun p => G.full p.1 p.2)
def Family.all : Head m d ⊕ Fin m → Fin r := Sum.elim G.head G.src

abbrev Relation (m d n : ℕ) (R : Type*) := Fin m → Matrix (Aux m d) (Fin n) R

def output (W : Relation m d n ℂ) (y : ListOf r b) (j : Fin n) (i : Fin m) :
    Coords b := fun p => ∑ l, W i (.inl l) j * dd (t l) (t i) u * y (G.src l) p

def available (W : Relation m d n ℂ) (y : ListOf r b) (z : ListOf r c) :
    Token m d r n b c → Flat b c :=
  Sum.elim (fun i => pair (y i) (z i))
    (Sum.elim (fun h => pair (y (G.part h.1)) (axis h.2))
    (Sum.elim (fun h => pair (axis h.2) (z (G.head h.1)))
      (fun h => pair (output G t u W y h.1 h.2) (z (G.src h.2)))))

def rawMat (W : Relation m d n ℂ) (y : ListOf r b) (z : ListOf r c) :
    Matrix (Fin b × Fin c) (Token m d r n b c) ℂ :=
  Matrix.of fun p j => available G t u W y z j p

def rawPoly (W : Relation m d n (MvPolynomial (Raw r b c) ℂ)) :
    Matrix (Fin b × Fin c) (Token m d r n b c) (MvPolynomial (Raw r b c) ℂ) :=
  Matrix.of fun p => Sum.elim (fun i => X (i,.inl p.1) * X (i,.inr p.2))
    (Sum.elim (fun h => X (G.part h.1,.inl p.1) * C (axis h.2 p.2))
    (Sum.elim (fun h => C (axis h.2 p.1) * X (G.head h.1,.inr p.2))
      (fun h => (∑ l, W h.2 (.inl l) h.1 * C (dd (t l) (t h.2) u) *
        X (G.src l,.inl p.1)) * X (G.src h.2,.inr p.2))))

theorem eval_raw (W : Relation m d n (MvPolynomial (Raw r b c) ℂ))
    (w : Raw r b c → ℂ) :
    (rawPoly G t u W).map (eval w) =
      rawMat G t u (fun i => (W i).map (eval w)) (rawY w) (rawZ w) := by
  ext p j
  rcases j with j|j|j|j <;>
    simp [rawPoly,Matrix.map_apply,rawMat,available,output,pair,rawY,rawZ]

def Open (n : ℕ) (y : ListOf r b) (z : ListOf r c) : Prop :=
  (∀ i, Function.Surjective (aug G y i).mulVec) ∧
  ∃ W : Relation m d n ℂ, (∀ i, aug G y i * W i = 0) ∧
    Function.Surjective (rawMat G t u W y z).mulVec

theorem make_open (W : Relation m d n ℂ) (y : ListOf r b) (z : ListOf r c)
    (hd : ∀ i, Function.Surjective (aug G y i).mulVec)
    (hw : ∀ i, aug G y i * W i = 0)
    (hr : Function.Surjective (rawMat G t u W y z).mulVec) :
    Chart (fun w : Raw r b c → ℂ => Open G t u n (rawY w) (rawZ w)) := by
  let D (i : Fin m) : Matrix (Fin d × Fin b) (Aux m d) (MvPolynomial (Raw r b c) ℂ) :=
    aug G (fun i p => X (i,.inl p)) i
  have de (i : Fin m) (w : Raw r b c → ℂ) : (D i).map (eval w) = aug G (rawY w) i := by
    ext p j
    cases j <;> simp [D,aug,Matrix.map_apply,rawY,apply_ite (eval w)]
  let w₀ := RectangularH3.Packet.pack y z
  have de₀ (i : Fin m) : (D i).map (eval w₀) = aug G y i := de i w₀
  have hD (i : Fin m) : Function.Surjective ((D i).map (eval w₀)).mulVec := by
    rw [de₀]; exact hd i
  have hK (i : Fin m) : (D i).map (eval w₀) * W i = 0 := by rw [de₀,hw]
  choose U hU hU₀ using fun i => polynomial_fix (D i) w₀ (W i) (hD i) (hK i)
  have h₀ : Function.Surjective ((rawPoly G t u U).map (eval w₀)).mulVec := by
    rw [eval_raw,show (fun i => (U i).map (eval w₀)) = W from funext hU₀]
    exact hr
  have ht : Chart (fun w : Raw r b c → ℂ => ∀ i, Function.Surjective (aug G (rawY w) i).mulVec) :=
    Chart.all fun i => (chart_surjective _ _ (hD i)).mono fun w h => by rwa [de] at h
  refine (ht.pair (chart_surjective _ _ h₀)).mono fun w h =>
    ⟨h.1,fun i => (U i).map (eval w),?_,?_⟩
  · intro i
    rw [← de,← Matrix.map_mul,hU]
    ext; simp
  rw [← eval_raw]
  exact h.2

end
#print axioms make_open
end RectangularH3.Packet.Multi
