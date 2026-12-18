import SplitCommon154

namespace RectangularH3.SmallWide.Split159

open RectangularH3.Packet RectangularH3.Packet.Star RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open Centered.AmbientCharge Matrix MvPolynomial
noncomputable section

variable {V J : Type*} {b c k e : ℕ}

def literalReceiverMatrix
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial V ℂ))
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → MvPolynomial V ℂ) :
    Matrix (Fin k × Fin e) J (MvPolynomial V ℂ) :=
  fun u j => vecMul (Y j) F u.1 * vecMul (Z j) G u.2

/-- Specialization of the actual polynomial receiver matrix reads exactly
the projected pair of the two physical row factors, with no new basis. -/
theorem literalReceiverMatrix_eval (p : V → ℂ)
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial V ℂ))
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → MvPolynomial V ℂ) (j : J) :
    ((literalReceiverMatrix F G Y Z).map (eval p)).col j =
      pair (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
        (vecMul (fun i => eval p (Z j i)) (G.map (eval p))) := by
  funext u
  rcases u with ⟨x,y⟩
  simp [Matrix.col,literalReceiverMatrix, pair, Matrix.vecMul,dotProduct,map_sum]

theorem span_literal_receiver_eval [Fintype J] (p : V → ℂ)
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial V ℂ))
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → MvPolynomial V ℂ)
    (h : Function.Surjective ((literalReceiverMatrix F G Y Z).map (eval p)).mulVec) :
    Submodule.span ℂ (Set.range (fun j => pair
      (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
      (vecMul (fun i => eval p (Z j i)) (G.map (eval p)))))=⊤ := by
  have ht : LinearMap.range ((literalReceiverMatrix F G Y Z).map (eval p)).mulVecLin = ⊤ := LinearMap.range_eq_top.mpr h
  rw [Matrix.range_mulVecLin] at ht
  have he : ((literalReceiverMatrix F G Y Z).map (eval p)).col =
      (fun j => pair (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
        (vecMul (fun i => eval p (Z j i)) (G.map (eval p)))) :=
    funext (literalReceiverMatrix_eval p F G Y Z)
  rwa [he] at ht

/-- A local slot basis witness yields the polynomial rank certificate;
the actual column formulas are kept fixed. -/
theorem surj_of_span_literal_receiver_eval [Fintype J] (p : V → ℂ)
    (F : Matrix (Fin b) (Fin k) (MvPolynomial V ℂ))
    (G : Matrix (Fin c) (Fin e) (MvPolynomial V ℂ))
    (Y : J → Fin b → MvPolynomial V ℂ) (Z : J → Fin c → MvPolynomial V ℂ)
    (h : Submodule.span ℂ (Set.range (fun j => pair
      (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
      (vecMul (fun i => eval p (Z j i)) (G.map (eval p)))))=⊤) :
    Function.Surjective ((literalReceiverMatrix F G Y Z).map (eval p)).mulVec := by
  change Function.Surjective ⇑((literalReceiverMatrix F G Y Z).map (eval p)).mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  have he : ((literalReceiverMatrix F G Y Z).map (eval p)).col =
      (fun j => pair (vecMul (fun i => eval p (Y j i)) (F.map (eval p)))
        (vecMul (fun i => eval p (Z j i)) (G.map (eval p)))) :=
    funext (literalReceiverMatrix_eval p F G Y Z)
  rwa [he]

variable {a r : ℕ} {M : Fin a → ℕ}

/-- From a polynomialized packet roster, individual rank specializations
need not use the same third factor. The common-open theorem unifies them.
Required inputs are the literal origin of each row and the stated
quotient/ordinary-head charts, not an additional span premise. -/
theorem grid_of_literal_receiver_matrices {Jg : Fin a → Type 0} [∀ g,Fintype (Jg g)]
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a)) (D : SplitAddress a r)
    (y : (V → ℂ) → ListOf r b) (z : (V → ℂ) → ListOf r c)
    (F : ∀ g,Matrix (Fin b) (Fin (b-M g)) (MvPolynomial V ℂ))
    (G : ∀ g,Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) (MvPolynomial V ℂ))
    (Y : ∀ g,Jg g → Fin b → MvPolynomial V ℂ)
    (Z : ∀ g,Jg g → Fin c → MvPolynomial V ℂ)
    (den : MvPolynomial V ℂ) (hden : den≠0)
    (hlocal : ∀ g,∃ p : V → ℂ, Function.Surjective
      ((literalReceiverMatrix (F g) (G g) (Y g) (Z g)).map (eval p)).mulVec)
    (hF : ∀ p,eval p den≠0 → ∀ g,
      QuotientSplit (labelRows (y p) (cyclicPivotLabel97 roster g)) ((F g).map (eval p)))
    (hG : ∀ p,eval p den≠0 → ∀ g,
      QuotientSplit (labelRows (z p) (cyclicThirdLabel97 roster next g)) ((G g).map (eval p)))
    (hhead : ∀ p,eval p den≠0 → ∀ g,Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows (y p) (cyclicPivotLabel97 roster (next.symm g)) * (F g).map (eval p))))
    (origins : ∀ p, eval p den≠0 → ∀ g j,
      box (axis g) (fun i => eval p (Y g j i)) (fun i => eval p (Z g j i)) ∈
        splitActual (cyclicPivotFirst97 roster) (y p) (z p) (cyclicPivotFull97 roster next)
          D.center D.slope D.velocity) :
    GridSpan a b c r := by
  apply grid_of_polynomial_receiver_certificates roster next D y z
    (fun g => literalReceiverMatrix (F g) (G g) (Y g) (Z g)) den hden hlocal
  intro p hp g h
  exact ⟨{
    F := (F g).map (eval p)
    G := (G g).map (eval p)
    middle := hF p hp g
    third := hG p hp g
    incoming := hhead p hp g
    T := Jg g
    Y := fun j i => eval p (Y g j i)
    Z := fun j i => eval p (Z g j i)
    origins := origins p hp g
    projected := span_literal_receiver_eval p (F g) (G g) (Y g) (Z g) h
  }⟩

#print axioms grid_of_literal_receiver_matrices
end
end RectangularH3.SmallWide.Split159
