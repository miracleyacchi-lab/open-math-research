import D8GaleArmX3760to41422
import D8GaleArmX3764to81422
import D8GaleArmX3768to121422
import D8GaleArmY3760to61422
import D8GaleArmY3766to121422
import D8GaleArmY37612to181422
import D8GaleArmY37618to241422
import D8GaleArmY37624to301422
import D8GaleArmY37630to361422
import D8GaleArmY37636to371422

namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 8000

def mark376XData1422 (i : Fin 12) (f : Fin 57) : Nat :=
  if h : i.val < 4 then armX376Result0to41422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 8 then armX376Result4to81422 ⟨i.val-4,by omega⟩ f
  else if h : i.val < 12 then armX376Result8to121422 ⟨i.val-8,by omega⟩ f
  else 0

theorem mark376_x_actual1422 (i : Fin 12) (f : Fin 57) :
    (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f) =
      (mark376XData1422 i f : ZMod 1009) := by
  unfold mark376XData1422
  split
  · let a : Fin 4 := ⟨i.val-0, by omega⟩
    let b : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_x376_physical0to41422 a f
    change (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 4 := ⟨i.val-4, by omega⟩
      let b : Fin 12 := ⟨4+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_x376_physical4to81422 a f
      change (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 4 := ⟨i.val-8, by omega⟩
        let b : Fin 12 := ⟨8+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_x376_physical8to121422 a f
        change (∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        omega

#print axioms mark376_x_actual1422

def mark376YData1422 (i : Fin 37) (f : Fin 57) : Nat :=
  if h : i.val < 6 then armY376Result0to61422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 12 then armY376Result6to121422 ⟨i.val-6,by omega⟩ f
  else if h : i.val < 18 then armY376Result12to181422 ⟨i.val-12,by omega⟩ f
  else if h : i.val < 24 then armY376Result18to241422 ⟨i.val-18,by omega⟩ f
  else if h : i.val < 30 then armY376Result24to301422 ⟨i.val-24,by omega⟩ f
  else if h : i.val < 36 then armY376Result30to361422 ⟨i.val-30,by omega⟩ f
  else if h : i.val < 37 then armY376Result36to371422 ⟨i.val-36,by omega⟩ f
  else 0

theorem mark376_y_actual1422 (i : Fin 37) (f : Fin 57) :
    (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,i.succ)) f) =
      (mark376YData1422 i f : ZMod 1009) := by
  unfold mark376YData1422
  split
  · let a : Fin 6 := ⟨i.val-0, by omega⟩
    let b : Fin 37 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_y376_physical0to61422 a f
    change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 6 := ⟨i.val-6, by omega⟩
      let b : Fin 37 := ⟨6+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_y376_physical6to121422 a f
      change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 6 := ⟨i.val-12, by omega⟩
        let b : Fin 37 := ⟨12+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_y376_physical12to181422 a f
        change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        split
        · let a : Fin 6 := ⟨i.val-18, by omega⟩
          let b : Fin 37 := ⟨18+a.val, by have := a.isLt; omega⟩
          have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
          have hh := arm_y376_physical18to241422 a f
          change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
          simpa only [hb, a] using hh
        ·
          split
          · let a : Fin 6 := ⟨i.val-24, by omega⟩
            let b : Fin 37 := ⟨24+a.val, by have := a.isLt; omega⟩
            have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
            have hh := arm_y376_physical24to301422 a f
            change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
            simpa only [hb, a] using hh
          ·
            split
            · let a : Fin 6 := ⟨i.val-30, by omega⟩
              let b : Fin 37 := ⟨30+a.val, by have := a.isLt; omega⟩
              have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
              have hh := arm_y376_physical30to361422 a f
              change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
              simpa only [hb, a] using hh
            ·
              split
              · let a : Fin 1 := ⟨i.val-36, by omega⟩
                let b : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
                have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
                have hh := arm_y376_physical36to371422 a f
                change (∑ j, (x 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
                simpa only [hb, a] using hh
              ·
                omega

#print axioms mark376_y_actual1422

def mark376Data1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim (fun i => (mark376XData1422 i f : ZMod 1009))
    (fun j => (mark376YData1422 j f : ZMod 1009))
def mark376Physical1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim
    (fun i => ∑ j, (y 376 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f)
    (fun j => ∑ i, (x 376 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j.succ)) f)
theorem mark376_storage_eq_physical1422 : mark376Data1422 = mark376Physical1422 := by
  funext a f
  rcases a with i|j
  · exact (mark376_x_actual1422 i f).symm
  · exact (mark376_y_actual1422 j f).symm
#print axioms mark376_storage_eq_physical1422
end RectangularH3.Case3aD8Gale
