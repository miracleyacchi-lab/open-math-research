import ElevenParametricRadial

namespace RectangularH3.ElevenCore

noncomputable def orderedPolynomialMinor {I : Type*} [DecidableEq I]
    (s t : I) (n h m k N : ℕ)
    (pick : Fin N → Row n h m k) (e : Fin N → Unknown n h m) :
    Matrix (Fin N) (Fin N) (MvPolynomial (ProductVariable I) ℂ) :=
  fun i j => parametricRows s t n h m k (pick i) (e j)

theorem orderedPolynomialMinor_replay {I : Type*} [DecidableEq I]
    (s t : I) (n h m k N : ℕ)
    (hd : s = t → n = m)
    (pick : Fin N → Row n h m k) (e : Fin N → Unknown n h m) :
    (orderedPolynomialMinor s t n h m k N pick e).map
      (MvPolynomial.eval (replayAssignment s n m)) =
    (fun i j => literalMatrixComplex n h m k (decide (s = t)) (pick i) (e j)) := by
  ext i j
  exact congrFun (congrFun (parametricRows_replay s t n h m k hd) (pick i)) (e j)

theorem orderedPolynomialMinor_witness {I : Type*} [DecidableEq I]
    (s t : I) (n h m k N : ℕ)
    (hd : s = t → n = m)
    (pick : Fin N → Row n h m k) (e : Fin N → Unknown n h m)
    (selected : List ℕ)
    (hm : concreteMinorInt n h m k N (decide (s = t)) selected =
      (fun i j => literalMatrixInt n h m k (decide (s = t)) (pick i) (e j)))
    (hc : ((concreteMinorInt n h m k N (decide (s = t)) selected).map
      (Int.castRingHom ℂ)).det ≠ 0) :
    ((orderedPolynomialMinor s t n h m k N pick e).map
      (MvPolynomial.eval (replayAssignment s n m))).det ≠ 0 := by
  rw [orderedPolynomialMinor_replay s t n h m k N hd pick e]
  rw [hm] at hc
  exact hc

#print axioms orderedPolynomialMinor_replay
#print axioms orderedPolynomialMinor_witness

end RectangularH3.ElevenCore
