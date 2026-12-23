import FourB9C17FullGale1225
import GaleVariablePeriod1225
namespace RectangularH3.Four.Multirow
open Nodal Gale
open scoped BigOperators
noncomputable section

theorem grid_four_b9_c17_multirow1225 : GridSpan 4 9 17 22 := by
  obtain ⟨X,Y,hB,hE⟩:=full_base_extra_gale17
  let eB : Fin 9≃BB17 := Fintype.equivOfCardEq (by simp)
  let eR : Fin 22≃RR17 := Fintype.equivOfCardEq (by simp [RR17])
  let eU : Fin 9≃UU17 := Fintype.equivOfCardEq (by simp [UU17])
  let eV : Fin 4≃VV17 := Fintype.equivOfCardEq (by simp [VV17])
  let x (p : Fin 22) (i : Fin 4) := X (eR p) i
  let y (p : Fin 22) (j : Fin 9) := Y (eR p) (eB j)
  let es : Fin 9↪Fin 22 := ⟨fun p=>eR.symm (base17 (eU p)), fun p q h=>eU.injective (base17.injective (eR.symm.injective h))⟩
  let et : Fin 4↪Fin 22 := ⟨fun p=>eR.symm (extra17 (eV p)), fun p q h=>eV.injective (extra17.injective (eR.symm.injective h))⟩
  let gB : Fin 2→Fin 9→ℂ := fun l p=>gammaBase17 l (eU p)
  let gE : Fin 1→Fin 4→ℂ := fun _ _=>1
  have hG := gale_relabel (Equiv.refl (Fin 4)) eB eR hB
  have hG' : GaleDirect es gB x y := by
    change GaleDirect (fun p : Fin 9 => eR.symm (base17 (eU p))) gB x y
    exact gale_subset2258 hG eU.toEmbedding
  have hJ := gale_relabel (Equiv.refl (Fin 4)) eB eR hE
  have hJ' : GaleDirect et gE x y := by
    change GaleDirect (fun p : Fin 4 => eR.symm (extra17 (eV p))) gE x y
    exact gale_subset2258 hJ eV.toEmbedding
  let w : Fin 3→ℕ := ![9,9,4]
  let k : Fin 3→ℕ := ![2,2,1]
  let e (t : Fin 3) : Fin (w t)↪Fin 22 := by
    refine Fin.cases ?_ (fun i=> ?_) t
    · exact es
    · refine Fin.cases ?_ (fun j=>?_) i
      · exact es
      · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
        exact et
  let G (t : Fin 3) : Fin (k t)→Fin (w t)→ℂ := by
    refine Fin.cases ?_ (fun i=> ?_) t
    · exact gB
    · refine Fin.cases ?_ (fun j=>?_) i
      · exact gB
      · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
        exact gE
  apply grid_of_gale_variable_period1225 w k (by decide +kernel) (by decide +kernel) e G
  intro t
  refine Fin.cases ?_ (fun i=>?_) t
  · refine ⟨x,y,?_⟩
    change GaleDirect es gB x y
    exact hG'
  · refine Fin.cases ?_ (fun j=>?_) i
    · refine ⟨x,y,?_⟩
      change GaleDirect es gB x y
      exact hG'
    · refine Fin.cases ?_ (fun z=>Fin.elim0 z) j
      refine ⟨x,y,?_⟩
      change GaleDirect et gE x y
      exact hJ'

#print axioms grid_four_b9_c17_multirow1225
end
end RectangularH3.Four.Multirow
