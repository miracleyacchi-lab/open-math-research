import D8GaleArmX3750to21422
import D8GaleArmX3752to61422
import D8GaleArmX3756to101422
import D8GaleArmX37510to121422
import D8GaleArmY3750to61422
import D8GaleArmY3756to121422
import D8GaleArmY37512to181422
import D8GaleArmY37518to241422
import D8GaleArmY37524to301422
import D8GaleArmY37530to361422
import D8GaleArmY37536to371422

namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 8000

def mark375XData1422 (i : Fin 12) (f : Fin 57) : Nat :=
  if h : i.val < 2 then armX375Result0to21422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 6 then armX375Result2to61422 ⟨i.val-2,by omega⟩ f
  else if h : i.val < 10 then armX375Result6to101422 ⟨i.val-6,by omega⟩ f
  else if h : i.val < 12 then armX375Result10to121422 ⟨i.val-10,by omega⟩ f
  else 0

theorem mark375_x_actual1422 (i : Fin 12) (f : Fin 57) :
    (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f) =
      (mark375XData1422 i f : ZMod 1009) := by
  unfold mark375XData1422
  split
  · let a : Fin 2 := ⟨i.val-0, by omega⟩
    let b : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_x375_physical0to21422 a f
    change (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 4 := ⟨i.val-2, by omega⟩
      let b : Fin 12 := ⟨2+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_x375_physical2to61422 a f
      change (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 4 := ⟨i.val-6, by omega⟩
        let b : Fin 12 := ⟨6+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_x375_physical6to101422 a f
        change (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        split
        · let a : Fin 2 := ⟨i.val-10, by omega⟩
          let b : Fin 12 := ⟨10+a.val, by have := a.isLt; omega⟩
          have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
          have hh := arm_x375_physical10to121422 a f
          change (∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
          simpa only [hb, a] using hh
        ·
          omega

#print axioms mark375_x_actual1422

def mark375YData1422 (i : Fin 37) (f : Fin 57) : Nat :=
  if h : i.val < 6 then armY375Result0to61422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 12 then armY375Result6to121422 ⟨i.val-6,by omega⟩ f
  else if h : i.val < 18 then armY375Result12to181422 ⟨i.val-12,by omega⟩ f
  else if h : i.val < 24 then armY375Result18to241422 ⟨i.val-18,by omega⟩ f
  else if h : i.val < 30 then armY375Result24to301422 ⟨i.val-24,by omega⟩ f
  else if h : i.val < 36 then armY375Result30to361422 ⟨i.val-30,by omega⟩ f
  else if h : i.val < 37 then armY375Result36to371422 ⟨i.val-36,by omega⟩ f
  else 0

theorem mark375_y_actual1422 (i : Fin 37) (f : Fin 57) :
    (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,i.succ)) f) =
      (mark375YData1422 i f : ZMod 1009) := by
  unfold mark375YData1422
  split
  · let a : Fin 6 := ⟨i.val-0, by omega⟩
    let b : Fin 37 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_y375_physical0to61422 a f
    change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 6 := ⟨i.val-6, by omega⟩
      let b : Fin 37 := ⟨6+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_y375_physical6to121422 a f
      change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 6 := ⟨i.val-12, by omega⟩
        let b : Fin 37 := ⟨12+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_y375_physical12to181422 a f
        change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        split
        · let a : Fin 6 := ⟨i.val-18, by omega⟩
          let b : Fin 37 := ⟨18+a.val, by have := a.isLt; omega⟩
          have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
          have hh := arm_y375_physical18to241422 a f
          change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
          simpa only [hb, a] using hh
        ·
          split
          · let a : Fin 6 := ⟨i.val-24, by omega⟩
            let b : Fin 37 := ⟨24+a.val, by have := a.isLt; omega⟩
            have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
            have hh := arm_y375_physical24to301422 a f
            change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
            simpa only [hb, a] using hh
          ·
            split
            · let a : Fin 6 := ⟨i.val-30, by omega⟩
              let b : Fin 37 := ⟨30+a.val, by have := a.isLt; omega⟩
              have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
              have hh := arm_y375_physical30to361422 a f
              change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
              simpa only [hb, a] using hh
            ·
              split
              · let a : Fin 1 := ⟨i.val-36, by omega⟩
                let b : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
                have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
                have hh := arm_y375_physical36to371422 a f
                change (∑ j, (x 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
                simpa only [hb, a] using hh
              ·
                omega

#print axioms mark375_y_actual1422

def mark375Data1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim (fun i => (mark375XData1422 i f : ZMod 1009))
    (fun j => (mark375YData1422 j f : ZMod 1009))
def mark375Physical1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim
    (fun i => ∑ j, (y 375 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f)
    (fun j => ∑ i, (x 375 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j.succ)) f)
theorem mark375_storage_eq_physical1422 : mark375Data1422 = mark375Physical1422 := by
  funext a f
  rcases a with i|j
  · exact (mark375_x_actual1422 i f).symm
  · exact (mark375_y_actual1422 j f).symm
#print axioms mark375_storage_eq_physical1422
end RectangularH3.Case3aD8Gale
