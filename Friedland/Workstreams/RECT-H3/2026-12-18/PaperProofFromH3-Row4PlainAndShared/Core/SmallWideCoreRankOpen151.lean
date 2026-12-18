import SmallWideCoreOrderedMatrix151
import SmallWideCoreChartOpen151

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {σ : Type*} {p k n m R G : ℕ}

/-- The certificate becomes an open rank condition in the actual marked
variables of the polynomial quotient chart. It does not assume that
independently chosen quotient rows remain free at other marks. -/
theorem core_ordered_rank_open151
    (x : Fin R → Fin p → MvPolynomial σ ℂ)
    (y : Fin R → Fin n → MvPolynomial σ ℂ)
    (F : Fin p → Fin m → Fin G → MvPolynomial σ ℂ)
    (extra : Fin R → Fin p → Fin G → MvPolynomial σ ℂ) (z : σ → ℂ)
    (hz : Function.Injective (coreOrderedMatrix151 (k := k)
      (fun l i => eval z (x l i)) (fun l u => eval z (y l u))
      (fun i j d => eval z (F i j d)) (fun l i d => eval z (extra l i d))).mulVec) :
    Contact.Generic (fun w => Function.Injective (coreOrderedMatrix151 (k := k)
      (fun l i => eval w (x l i)) (fun l u => eval w (y l u))
      (fun i j d => eval w (F i j d)) (fun l i d => eval w (extra l i d))).mulVec) := by
  let M := coreOrderedMatrix151 (k := k) x y F extra
  have hM (w : σ → ℂ) : M.map (eval w) =
      coreOrderedMatrix151 (k := k) (fun l i => eval w (x l i)) (fun l u => eval w (y l u))
        (fun i j d => eval w (F i j d)) (fun l i d => eval w (extra l i d)) :=
    coreOrderedMatrix_map151 (eval w) x y F extra
  exact (Contact.generic_injective M ⟨z,by rwa [hM]⟩).mono
    (fun w hw => by rwa [hM] at hw)

#print axioms core_ordered_rank_open151
end
end RectangularH3.FortyEight.SmallWide
