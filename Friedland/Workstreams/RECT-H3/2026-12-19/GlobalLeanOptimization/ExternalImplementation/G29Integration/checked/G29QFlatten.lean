import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
namespace RectangularH3.External.G29

private theorem ordinaryOfFn_getBang {A : Type*} [Inhabited A] {n : Nat}
    (l : List A) (h : l.length = n) : List.ofFn (fun i : Fin n => l[i.val]!) = l := by
  subst n
  calc
    _ = List.ofFn (fun i : Fin l.length => l[i.val]'i.isLt) := by
      congr 1
      funext i
      exact getElem!_pos l i.val i.isLt
    _ = _ := List.ofFn_getElem

theorem readback_rectangle_q01 (q : List (List Nat)) (h₀ : q.length = 24)
    (h₁ : ∀ i : Fin 24, (q[i.val]!).length = 46) :
    List.ofFn (fun j : Fin (24 * 46) =>
      let z := (finProdFinEquiv : Fin 24 × Fin 46 ≃ Fin (24*46)).symm j
      (q[z.1.val]!)[z.2.val]!) = q.flatten := by
  let qf (j : Fin (24*46)) : Nat :=
    let z := (finProdFinEquiv : Fin 24 × Fin 46 ≃ Fin (24*46)).symm j
    (q[z.1.val]!)[z.2.val]!
  change List.ofFn qf = _
  rw [List.ofFn_mul (m := 24) (n := 46)]
  congr 1
  calc
    _ = List.ofFn (fun i : Fin 24 => q[i.val]!) := by
      congr 1
      funext i
      have hi : ∀ j : Fin 46,
          qf ⟨i.val * 46 + j.val, by omega⟩ =
            (q[i.val]!)[j.val]! := by
        intro j
        have h : (⟨i.val * 46 + j.val, by omega⟩ : Fin (1103+1)) =
            finProdFinEquiv (i,j) := by
          apply Fin.ext
          change i.val * 46 + j.val = j.val + 46 * i.val
          omega
        unfold qf
        rw [h, Equiv.symm_apply_apply]
      simp only [hi]
      exact ordinaryOfFn_getBang _ (h₁ i)
    _ = _ := ordinaryOfFn_getBang _ (h₀)

#print axioms readback_rectangle_q01
end RectangularH3.External.G29
