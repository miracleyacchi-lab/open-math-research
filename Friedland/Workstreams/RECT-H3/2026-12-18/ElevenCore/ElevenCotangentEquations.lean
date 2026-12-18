import ElevenGlobalKernel

namespace RectangularH3.ElevenCore

open scoped BigOperators

def coordX {I : Type*} (x : ProductVariable I → ℂ)
    (s : I) (j u : ℕ) := x (s,j,false,u)

def coordY {I : Type*} (x : ProductVariable I → ℂ)
    (s : I) (j v : ℕ) := x (s,j,true,v)

/-- Coordinate equations for annihilating radial products, product
variations, marked rows and the two unmarked rows. -/
def CotangentBlock {I : Type*} [DecidableEq I]
    (s t : I) (n h m k : ℕ) (x : ProductVariable I → ℂ)
    (z : Unknown n h m → ℂ) : Prop :=
  (∀ j : Fin (8*n-h), ∀ l : Fin (8*m-k),
    ∑ u : Fin 8, ∑ v : Fin m,
      coordX x t l.val u.val * coordY x t l.val v.val * z (j,u,v) = 0) ∧
  (∀ j : Fin (8*n-h), ∀ v : Fin m,
    ∑ u : Fin 8, coordX x s j.val u.val * z (j,u,v) = 0) ∧
  (s = t → ∀ j : Fin (8*n-h), ∀ u : Fin 8,
    ∑ v : Fin m, coordY x s j.val v.val * z (j,u,v) = 0) ∧
  (∀ w : Fin n, ∀ i : Fin 6, ∀ v : Fin m,
    ∑ j : Fin (8*n-h),
      coordX x s j.val i.val * coordY x s j.val w.val *
        z (j,⟨i.val,by omega⟩,v) = 0) ∧
  (∀ w : Fin n, ∀ i : Fin 2, ∀ u : Fin 8, ∀ v : Fin m,
    ∑ j : Fin (8*n-h),
      coordX x s j.val (6+i.val) * coordY x s j.val w.val * z (j,u,v) = 0)

theorem cotangentBlock_matrix_zero {I : Type*} [DecidableEq I]
    (s t : I) (n h m k : ℕ) (x : ProductVariable I → ℂ)
    (z : Unknown n h m → ℂ)
    (hz : CotangentBlock s t n h m k x z) :
    ((parametricRows s t n h m k).map (MvPolynomial.eval x)).mulVec z = 0 := by
  classical
  obtain ⟨h1,h2,h3,h4,h5⟩ := hz
  funext r
  rcases r with ⟨a,l⟩ | r
  · simpa [Matrix.mulVec, dotProduct, parametricRows, Fintype.sum_prod_type,
      coordX, coordY] using h1 a l
  rcases r with ⟨a,v⟩ | r
  · simpa [Matrix.mulVec, dotProduct, parametricRows, Fintype.sum_prod_type,
      coordX, coordY] using h2 a v
  rcases r with ⟨a,u⟩ | r
  · by_cases he : s = t
    · simpa [Matrix.mulVec, dotProduct, parametricRows, Fintype.sum_prod_type,
        coordX, coordY, he] using h3 he a u
    · simp [Matrix.mulVec, dotProduct, parametricRows, he]
  rcases r with ⟨w,i,v⟩ | ⟨w,i,u,v⟩
  · simpa [Matrix.mulVec, dotProduct, parametricRows, Fintype.sum_prod_type,
      coordX, coordY, Fin.ext_iff] using h4 w i v
  · simpa [Matrix.mulVec, dotProduct, parametricRows, Fintype.sum_prod_type,
      coordX, coordY] using h5 w i u v

theorem adjacent_cotangent_zero {I : Type*} [Fintype I] [DecidableEq I]
    (typ : I → Fin 5) (q : ℕ)
    (ht : ∀ i, (typ i).val = q ∨ (typ i).val = q+1) :
    ∃ x : ProductVariable I → ℂ,
      ∀ z : GlobalUnknown typ → ℂ,
        (∀ s t, CotangentBlock s t (blockWidth (typ s)) (blockHeight (typ s))
          (blockWidth (typ t)) (blockHeight (typ t)) x
          (fun p => z ⟨s,t,p⟩)) → z = 0 := by
  obtain ⟨x,hg,_⟩ := adjacent_global_kernel typ q ht
  refine ⟨x, fun z hz => hg z ?_⟩
  funext r
  exact congrFun (cotangentBlock_matrix_zero _ _ _ _ _ _ x _ (hz r.1 r.2.1)) r.2.2

#print axioms adjacent_cotangent_zero

end RectangularH3.ElevenCore
