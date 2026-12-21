import D8GaleArmX3770to41422
import D8GaleArmX3774to81422
import D8GaleArmX3778to121422
import D8GaleArmY3770to61422
import D8GaleArmY3776to121422
import D8GaleArmY37712to181422
import D8GaleArmY37718to241422
import D8GaleArmY37724to301422
import D8GaleArmY37730to361422
import D8GaleArmY37736to371422

namespace RectangularH3.Case3aD8Gale
open scoped BigOperators
set_option maxRecDepth 8000

def mark377XData1422 (i : Fin 12) (f : Fin 57) : Nat :=
  if h : i.val < 4 then armX377Result0to41422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 8 then armX377Result4to81422 ⟨i.val-4,by omega⟩ f
  else if h : i.val < 12 then armX377Result8to121422 ⟨i.val-8,by omega⟩ f
  else 0

theorem mark377_x_actual1422 (i : Fin 12) (f : Fin 57) :
    (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f) =
      (mark377XData1422 i f : ZMod 1009) := by
  unfold mark377XData1422
  split
  · let a : Fin 4 := ⟨i.val-0, by omega⟩
    let b : Fin 12 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_x377_physical0to41422 a f
    change (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 4 := ⟨i.val-4, by omega⟩
      let b : Fin 12 := ⟨4+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_x377_physical4to81422 a f
      change (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 4 := ⟨i.val-8, by omega⟩
        let b : Fin 12 := ⟨8+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_x377_physical8to121422 a f
        change (∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (b.succ,j)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        omega

#print axioms mark377_x_actual1422

def mark377YData1422 (i : Fin 37) (f : Fin 57) : Nat :=
  if h : i.val < 6 then armY377Result0to61422 ⟨i.val-0,by omega⟩ f
  else if h : i.val < 12 then armY377Result6to121422 ⟨i.val-6,by omega⟩ f
  else if h : i.val < 18 then armY377Result12to181422 ⟨i.val-12,by omega⟩ f
  else if h : i.val < 24 then armY377Result18to241422 ⟨i.val-18,by omega⟩ f
  else if h : i.val < 30 then armY377Result24to301422 ⟨i.val-24,by omega⟩ f
  else if h : i.val < 36 then armY377Result30to361422 ⟨i.val-30,by omega⟩ f
  else if h : i.val < 37 then armY377Result36to371422 ⟨i.val-36,by omega⟩ f
  else 0

theorem mark377_y_actual1422 (i : Fin 37) (f : Fin 57) :
    (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,i.succ)) f) =
      (mark377YData1422 i f : ZMod 1009) := by
  unfold mark377YData1422
  split
  · let a : Fin 6 := ⟨i.val-0, by omega⟩
    let b : Fin 37 := ⟨0+a.val, by have := a.isLt; omega⟩
    have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
    have hh := arm_y377_physical0to61422 a f
    change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
    simpa only [hb, a] using hh
  ·
    split
    · let a : Fin 6 := ⟨i.val-6, by omega⟩
      let b : Fin 37 := ⟨6+a.val, by have := a.isLt; omega⟩
      have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
      have hh := arm_y377_physical6to121422 a f
      change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
      simpa only [hb, a] using hh
    ·
      split
      · let a : Fin 6 := ⟨i.val-12, by omega⟩
        let b : Fin 37 := ⟨12+a.val, by have := a.isLt; omega⟩
        have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
        have hh := arm_y377_physical12to181422 a f
        change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
        simpa only [hb, a] using hh
      ·
        split
        · let a : Fin 6 := ⟨i.val-18, by omega⟩
          let b : Fin 37 := ⟨18+a.val, by have := a.isLt; omega⟩
          have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
          have hh := arm_y377_physical18to241422 a f
          change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
          simpa only [hb, a] using hh
        ·
          split
          · let a : Fin 6 := ⟨i.val-24, by omega⟩
            let b : Fin 37 := ⟨24+a.val, by have := a.isLt; omega⟩
            have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
            have hh := arm_y377_physical24to301422 a f
            change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
            simpa only [hb, a] using hh
          ·
            split
            · let a : Fin 6 := ⟨i.val-30, by omega⟩
              let b : Fin 37 := ⟨30+a.val, by have := a.isLt; omega⟩
              have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
              have hh := arm_y377_physical30to361422 a f
              change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
              simpa only [hb, a] using hh
            ·
              split
              · let a : Fin 1 := ⟨i.val-36, by omega⟩
                let b : Fin 37 := ⟨36+a.val, by have := a.isLt; omega⟩
                have hb : b = i := Fin.ext (by dsimp [b,a]; omega)
                have hh := arm_y377_physical36to371422 a f
                change (∑ j, (x 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (j,b.succ)) f) = _ at hh
                simpa only [hb, a] using hh
              ·
                omega

#print axioms mark377_y_actual1422

def mark377Data1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim (fun i => (mark377XData1422 i f : ZMod 1009))
    (fun j => (mark377YData1422 j f : ZMod 1009))
def mark377Physical1422 (a : Fin 12 ⊕ Fin 37) (f : Fin 57) : ZMod 1009 :=
  a.elim
    (fun i => ∑ j, (y 377 j : ZMod 1009) * flatN1422 (finProdFinEquiv (i.succ,j)) f)
    (fun j => ∑ i, (x 377 i : ZMod 1009) * flatN1422 (finProdFinEquiv (i,j.succ)) f)
theorem mark377_storage_eq_physical1422 : mark377Data1422 = mark377Physical1422 := by
  funext a f
  rcases a with i|j
  · exact (mark377_x_actual1422 i f).symm
  · exact (mark377_y_actual1422 j f).symm
#print axioms mark377_storage_eq_physical1422
end RectangularH3.Case3aD8Gale
