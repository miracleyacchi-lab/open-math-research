import AxisPivotFan
import AxisPivotRead

/-! A single genuine marked configuration with one pivot, q common
real marks and d exclusive real marks. The row for colour i detects
exactly the i coordinate at the pivot; no disjointness is asserted yet. -/
namespace RectangularH3.AxisGraph.Pivot
open Nodal Gale
noncomputable section
variable {B A R : Type} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
variable {q d : ℕ}

def overlap (e : Keys q d ↪ R) : Fan d (Group q) → R :=
  tag (fun i : Fin d => group e i.succ) (e (.inr 0))

theorem local_rows (s : Keys q d ↪ B) (p : B ⊕ A → Fin (d+1))
    (v : B ⊕ A → ℂ) (hv : Function.Injective v) (w : Fin (d+1) → ℂ)
    (H : ∀ g, Simultaneous (realMarks (group s g) A) p v w) :
    let r := fun g => s (.inr g)
    GaleDirect (overlap (labelMarks s p r)) charge (left p r v w) (right p r) := by
  intro r F hF hsum
  let P := F (.inr ())
  let V (i : Fin d) (t : Group q) := F (.inl (i,t))
  have hP : Ann (left p r v w) (right p r) (.inl (r 0)) P := hF (.inr ())
  have hV (i : Fin d) (t : Group q) : Ann (left p r v w) (right p r)
      (.inl (group s i.succ t)) (V i t) := hF (.inl (i,t))
  have hs (i : Fin d) (j : B) (l : Row A) :
      (∑ t, V i t j l) + P j l = 0 := by
    have h := hsum i j l
    rw [charge_sum] at h
    exact h
  have hzero : P = 0 := by
    apply ann_zero_of_base hv hP
    intro g
    cases g using Fin.cases with
    | zero => exact mark_zero hP _
    | succ i =>
      let U : Group q → B → Row A → ℂ := fun t => t.elim P (fun k => V i (some k))
      have hU (t : Group q) : Ann (left p r v w) (right p r)
          (.inl (group s 0 t)) (U t) := by
        cases t with
        | none => exact hP
        | some k => exact hV i (some k)
      have cut (j : B) (l : Row A) (hz : V i none j l = 0) : ∑ t, U t j l = 0 := by
        have h := hs i j l
        rw [Fintype.sum_option,hz,zero_add] at h
        rw [Fintype.sum_option,add_comm]
        exact h
      have hmark : V i none (r i.succ) none = 0 := mark_zero (hV i none) _
      have hrows (z : B ⊕ A) (hz : p z = i.succ) :
          ∑ t, U t (read p r z).1 (read p r z).2 = 0 := by
        apply cut
        rw [read_eq hv (hV i none),hz,hmark,mul_zero]
      exact read_at hv (H 0) U hU i.succ (cut _ _ hmark) hrows none
  rintro (⟨i,t⟩|_)
  · apply direct_at (r:=r) hv (H i.succ) (V i) (hV i) _ t
    intro j l
    have he := hs i j l
    rw [hzero,Pi.zero_apply,Pi.zero_apply,add_zero] at he
    exact he
  · exact hzero

theorem overlap_witness (s : Keys q d ↪ B) (p : B ⊕ A → Fin (d+1))
    (hc : ∀ g, Capacity (realMarks (group s g) A) p) :
    let r := fun g => s (.inr g)
    ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
      GaleDirect (overlap (labelMarks s p r)) charge x y := by
  intro r
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let e := Fintype.equivFin (B ⊕ A)
  let v (q : B ⊕ A) : ℂ := ((e q).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hn (q : B ⊕ A) : v q ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((e q).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w,hw⟩ := (Contact.generic_forall
    (fun g => generic_simultaneous _ _ v hv hn (hc g))).nonempty
  exact ⟨_,_,local_rows s p v hv w hw⟩

#print axioms local_rows
#print axioms overlap_witness
end
end RectangularH3.AxisGraph.Pivot
