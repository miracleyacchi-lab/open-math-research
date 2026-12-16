import PencilSteinerGrid
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

abbrev CyclicSize (k : ℕ) := 6*k+1
abbrev CyclicPoint (k : ℕ) := ZMod (CyclicSize k)
abbrev CyclicLines (k : ℕ) := k*(CyclicSize k)

instance (k : ℕ) : NeZero (CyclicSize k) := ⟨by unfold CyclicSize; omega⟩

abbrev Differences (k : ℕ) := CyclicPoint k → Fin k × CyclicPoint k × CyclicPoint k × CyclicPoint k

def CyclicVerified (k : ℕ) (base : Fin k → List (CyclicPoint k)) (W : Differences k) : Prop :=
  ∀ δ : CyclicPoint k, δ≠0 →
    let (b,u,v,w) := W δ
    (base b).Perm [u,v,w] ∧ v-u=δ ∧ u≠w ∧ v≠w

def pointOrder (k : ℕ) : CyclicPoint k ≃ Fin (CyclicSize k) :=
  Fintype.equivFinOfCardEq (ZMod.card _)

def lineOrder (k : ℕ) : (Fin k × Fin (CyclicSize k)) ≃ Fin (CyclicLines k) :=
  Fintype.equivFinOfCardEq (by simp)

def symbolicLine {k : ℕ} (base : Fin k → List (CyclicPoint k)) (i : Fin (CyclicLines k)) :
    Finset (Fin (CyclicSize k)) :=
  let (b,u) := (lineOrder k).symm i
  ((base b).map (fun p => pointOrder k (p+(pointOrder k).symm u))).toFinset

theorem line_translation {k : ℕ} (base : Fin k → List (CyclicPoint k))
    (b : Fin k) (u : CyclicPoint k) :
    symbolicLine base (lineOrder k (b,pointOrder k u)) =
      ((base b).map (fun p => pointOrder k (p+u))).toFinset := by
  simp [symbolicLine]

/-- A fixed list of witnesses for the nonzero cyclic differences is
sufficient. Every pair of heads is covered by the same algebraic translate. -/
theorem cyclic_cover {k : ℕ} (base : Fin k → List (CyclicPoint k))
    (W : Differences k) (V : CyclicVerified k base W)
    (i j : Fin (CyclicSize k)) (h : i≠j) :
    ∃ ℓ w, symbolicLine base ℓ = {i,j,w} ∧ i≠w ∧ j≠w := by
  let E := pointOrder k
  let x := E.symm i
  let y := E.symm j
  have hn : y-x≠0 := sub_ne_zero.mpr (fun e => h.symm (E.symm.injective e))
  have D := V _ hn
  rcases hW : W (y-x) with ⟨b,u,v,w⟩
  rw [hW] at D
  obtain ⟨hb,hd,huw,hvw⟩ := D
  let t := x-u
  have hu : u+t=x := by dsimp [t]; ring
  have hv : v+t=y := by dsimp [t]; linear_combination hd
  have Ei : E (u+t)=i := by rw [hu]; exact E.apply_symm_apply _
  have Ej : E (v+t)=j := by rw [hv]; exact E.apply_symm_apply _
  have hiw : i≠E (w+t) := fun H =>
    huw (add_right_cancel (E.injective (Ei.trans H)))
  have hjw : j≠E (w+t) := fun H =>
    hvw (add_right_cancel (E.injective (Ej.trans H)))
  refine ⟨lineOrder k (b,E t),E (w+t),?_,hiw,hjw⟩
  have H := List.toFinset_eq_of_perm _ _ (hb.map (fun p => E (p+t)))
  rw [line_translation,H]
  change [E (u+t),E (v+t),E (w+t)].toFinset = {i,j,E (w+t)}
  rw [Ei,Ej,List.toFinset_cons,List.toFinset_cons,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]

def designOfCyclic (k : ℕ) (base : Fin k → List (CyclicPoint k)) (W : Differences k)
    (V : CyclicVerified k base W) : Design (CyclicSize k) (CyclicLines k) := by
  refine ⟨symbolicLine base,cyclic_cover base W V,?_⟩
  unfold CyclicSize CyclicLines
  rw [show 6*k+1-1=6*k by omega]
  ring

#print axioms designOfCyclic
end
end RectangularH3.ShortPencil.Steiner
