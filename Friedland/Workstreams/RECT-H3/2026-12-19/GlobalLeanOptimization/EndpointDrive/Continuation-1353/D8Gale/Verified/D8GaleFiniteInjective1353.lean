import D8GaleFiniteLift1353

namespace RectangularH3.Gale
open Matrix
noncomputable section

variable {A B R S J : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

/-- The local certificate may establish modular injectivity by exact
kernel factorization. No large inverse of the full integer test is emitted. -/
theorem actual_gale_of_mod_injective1353 {p : Nat} [Fact p.Prime]
    (s : S → R) (L : J → S → ℤ) (x : R → A → ℤ) (y : R → B → ℤ)
    (hI : Function.Injective ((integralGaleTest s L x y).map (Int.castRingHom (ZMod p))).mulVec) :
    GaleDirect s (fun r t => (L r t : ℂ)) (fun q i => (x q i : ℂ)) (fun q j => (y q j : ℂ)) := by
  classical
  let M := (integralGaleTest s L x y).map (Int.castRingHom (ZMod p))
  let f := Matrix.toLin' M
  have hf : Function.Injective f := hI
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  apply actual_gale_of_mod_left_inverse1353 s L x y (LinearMap.toMatrix' g)
  have he := congrArg (fun u => LinearMap.toMatrix' u) hg
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id,f,LinearMap.toMatrix'_toLin',M] using he

#print axioms actual_gale_of_mod_injective1353
end
end RectangularH3.Gale
