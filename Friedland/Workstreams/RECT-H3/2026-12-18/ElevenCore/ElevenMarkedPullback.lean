import ElevenQuotientPullback

namespace RectangularH3.ElevenCore

open scoped BigOperators

/-- A row identity of covectors implies its coordinate identity after
evaluation on the image of an ambient basis vector. -/
theorem row_covector_coordinate {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ) (a : Fin r → ℂ)
    (h : ∑ j, a j • β j = 0)
    (u : Fin 8) (v : Fin m) :
    ∑ j, a j * pullbackCoordinates F (β j) (u,v) = 0 := by
  have hh := congrArg (fun f : V →ₗ[ℂ] ℂ =>
    f (F (Pi.single (u,v) 1))) h
  simpa [pullbackCoordinates, LinearMap.sum_apply, LinearMap.smul_apply] using hh

/-- Marked rows only need the covector identity on their own row image. -/
theorem marked_row_coordinate {m r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (F : Ambient m →ₗ[ℂ] V)
    (β : Fin r → V →ₗ[ℂ] ℂ) (a : Fin r → ℂ)
    (i : Fin 8)
    (h : ∀ v : Fin m → ℂ,
      ∑ j, a j * β j (F (pureCoordinates (Pi.single i 1) v)) = 0)
    (v : Fin m) :
    ∑ j, a j * pullbackCoordinates F (β j) (i,v) = 0 := by
  classical
  have he : pureCoordinates (Pi.single i 1) (Pi.single v 1) =
      (Pi.single (i,v) 1 : Ambient m) := by
    funext p
    rcases p with ⟨u,w⟩
    by_cases hu : u = i <;> by_cases hw : w = v <;>
      simp [pureCoordinates, Pi.single_apply, hu, hw, Prod.ext_iff]
  simpa [pullbackCoordinates, he] using h (Pi.single v 1)

theorem quotient_all_cotangent {I : Type*} [DecidableEq I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s t : I) (n h m k : ℕ) (x : ProductVariable I → ℂ)
    (F : Ambient m →ₗ[ℂ] V)
    (β : Fin (8*n-h) → V →ₗ[ℂ] ℂ)
    (hr : ∀ l : Fin (8*m-k), F (pureCoordinates
      (fun u => coordX x t l.val u.val)
      (fun v => coordY x t l.val v.val)) = 0)
    (hx : ∀ j b, β j (F (pureCoordinates
      (fun u => coordX x s j.val u.val) b)) = 0)
    (hy : s = t → ∀ j a, β j (F (pureCoordinates a
      (fun v => coordY x s j.val v.val))) = 0)
    (hm : ∀ (w : Fin n) (i : Fin 6) (v : Fin m → ℂ),
      ∑ j : Fin (8*n-h), (coordX x s j.val i.val *
        coordY x s j.val w.val) *
        β j (F (pureCoordinates (Pi.single (⟨i.val,by omega⟩ : Fin 8) 1) v)) = 0)
    (ht : ∀ (w : Fin n) (i : Fin 2),
      ∑ j : Fin (8*n-h), (coordX x s j.val (6+i.val) *
        coordY x s j.val w.val) • β j = 0) :
    CotangentBlock s t n h m k x
      (fun p => pullbackCoordinates F (β p.1) p.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j l
    exact quotient_radial_equation F (β j) _ _ (hr l)
  · intro j v
    exact quotient_first_variation F (β j) _ (hx j) v
  · intro he j u
    exact quotient_second_variation F (β j) _ (hy he j) u
  · intro w i v
    exact marked_row_coordinate F β _ _ (hm w i) v
  · intro w i u v
    exact row_covector_coordinate F β _ (ht w i) u v

#print axioms quotient_all_cotangent

end RectangularH3.ElevenCore
