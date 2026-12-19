import SmallWideCoreReceipt157

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open RectangularH3.SmallWide.RepChart153
open scoped BigOperators
noncomputable section

def orderedExtra157 {K : Type*} [Semiring K] {p n m R G : ℕ}
    (same : Bool) (cols : Fin m → Fin n) (y : Fin R → Fin n → K)
    (F : Matrix (Fin p × Fin m) (Fin G) K) (l : Fin R) (i : Fin p) (d : Fin G) : K :=
  if same then ∑ j, y l (cols j) * F (i,j) d else 0

/-- The same finite modular certificate interface for every cross and
same-list diagonal case. No occurrence of an unknown integer lift is
left in its small reduced-rank premise. -/
theorem stable_bulk_lifts157 {r p k n m R T s G : ℕ} [Fact r.Prime]
    (x : Fin R → Fin p → ℤ) (y : Fin R → Fin n → ℤ)
    (D : Matrix (Fin T) (Fin p × Fin m) ℤ) (e : (Fin p × Fin m) ≃ Fin T ⊕ Fin G)
    (F : Matrix (Fin p × Fin m) (Fin G) (ZMod r))
    (same : Bool) (cols : Fin m → Fin n)
    (hP : (pivotLeft (D.map (Int.castRingHom (ZMod r))) e).det ≠ 0)
    (hF : D.map (Int.castRingHom (ZMod r)) * F = 0)
    (J : Matrix (Fin R) (Fin s) (ZMod r))
    (hSize : Fintype.card (Unselected149 p k × Fin n) + s = R)
    (hU : Function.Surjective (unselectedCore157 (k := k)
      (fun l i => (x l i : ZMod r)) (fun l j => (y l j : ZMod r))).mulVec)
    (hJC : Function.Injective J.mulVec)
    (hJ0 : unselectedCore157 (k := k) (fun l i => (x l i : ZMod r))
      (fun l j => (y l j : ZMod r)) * J = 0)
    (hR : Function.Injective (coreOrderedMatrix151 (k := k) (fun l i => (x l i : ZMod r))
        (fun l j => (y l j : ZMod r)) (fun i j d => F (i,j) d)
        (orderedExtra157 same cols (fun l j => (y l j : ZMod r)) F) *
        liftKernelColumns151 J).mulVec) :
    ∃ F₀ : Matrix (Fin p × Fin m) (Fin G) ℤ, D * F₀ = 0 ∧
      F₀.map (Int.castRingHom (ZMod r)) = F ∧
      Function.Injective ((coreOrderedMatrix151 (k := k) x y
        (fun i j d => F₀ (i,j) d) (orderedExtra157 same cols y F₀)).map (Int.castRingHom ℂ)).mulVec := by
  have hJ := kernel_from_modular_frame157 _ J (by simpa using hSize) hU hJC hJ0
  apply modular_reduced_lifts_raw157 x y D e F hP hF J hJ (orderedExtra157 same cols y)
  intro F₀ hF₀
  have hE : (fun l i d => ((orderedExtra157 (K := ℤ) same cols y F₀ l i d : ℤ) : ZMod r)) =
      orderedExtra157 same cols (fun l j => (y l j : ZMod r)) F := by
    funext l i d
    cases same
    · simp [orderedExtra157]
    · have hh (j : Fin m) : (F₀ (i,j) d : ZMod r) = F (i,j) d :=
        congrFun (congrFun hF₀ (i,j)) d
      simp [orderedExtra157,Int.cast_sum,hh]
  rwa [hE]

#print axioms stable_bulk_lifts157
end
end RectangularH3.FortyEight.SmallWide
