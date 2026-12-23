import FourB9LocalToFull1059
import GaleUniformPeriod2258

namespace RectangularH3.Four.Multirow
open Nodal Gale
noncomputable section

theorem grid_four_b9_c15_multirow1059 : GridSpan 4 9 15 21 := by
  obtain ⟨X,Y,h⟩ := b9_full_gale1059
  let eB : Fin 9≃BB1059 := Fintype.equivOfCardEq (by simp)
  let eR : Fin 21≃RR1059 := Fintype.equivOfCardEq (by simp)
  let eJ : Fin 6≃JJ1059 := Fintype.equivOfCardEq (by simp)
  let x (p : Fin 21) (i : Fin 4) := X (eR p) i
  let y (p : Fin 21) (j : Fin 9) := Y (eR p) (eB j)
  let Γ : Matrix (Fin 6) (Fin 21) ℂ := fun l p=>gamma1059 (eJ l) (eR p)
  have hG := gale_relabel (Equiv.refl (Fin 4)) eB eR h
  have hG' : GaleDirect (fun p : Fin 21=>p) (fun l p=>gamma1059 l (eR p)) x y := by
    simpa [Function.comp_def,x,y] using gale_subset2258 hG eR.toEmbedding
  refine grid_of_gale1920 (by decide : 6+15=21) x y Γ ?_
  intro F hF hsum
  apply hG' F hF
  intro l j i
  simpa [Γ] using hsum (eJ.symm l) j i

#print axioms grid_four_b9_c15_multirow1059
end
end RectangularH3.Four.Multirow
