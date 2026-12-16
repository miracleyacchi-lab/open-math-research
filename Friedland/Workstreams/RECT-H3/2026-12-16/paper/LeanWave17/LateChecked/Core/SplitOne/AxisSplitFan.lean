import AxisSplitRead

/-! Simultaneous group detection at a common pivot. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Pivot
noncomputable section
variable {I B A G H : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype H]
variable [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq H]
variable {p : B ⊕ A → G} {v : B ⊕ A → ℂ} {r : G → B} {w : G → ℂ}

theorem fan (e : H → I ↪ B) (u : B) (hu : ∀ i j, e i j≠u)
    (hv : Function.Injective v)
    (he : ∀ i, Simultaneous (realMarks (e i) A) p v w)
    (hr : ∀ g, r g≠u → ∃ i k, e i k=r g ∧
      Simultaneous (realMarks (replace (e i) k u (hu i)) A) p v w) :
    GaleDirect (tag (fun i j => .inl (e i j)) (fun _ : Fin 1 => .inl u))
      (wt (fun _ _ => 1)) (left p r v w) (right p r) := by
  intro F hF hs t
  let P := F (.inr 0)
  let V (i : H) (j : I) := F (.inl (i,j))
  have hP : Ann (left p r v w) (right p r) (.inl u) P := hF (.inr 0)
  have hV (i : H) (j : I) : Ann (left p r v w) (right p r) (.inl (e i j)) (V i j) :=
    hF (.inl (i,j))
  have hc (i : H) (b : B) (a : Row A) : (∑ j, V i j b a)+P b a=0 := by
    have h := hs i b a
    rw [wt_sum] at h
    simp only [Fintype.sum_unique,one_mul] at h
    exact h
  have hz : P=0 := by
    apply ann_zero_of_base hv hP
    intro g
    by_cases h : r g=u
    · rw [h]; exact mark_zero hP _
    obtain ⟨i,k,hk,H⟩ := hr g h
    exact read_private (e i) k u (hu i) g hk hv H (V i) (hV i) P hP (hc i)
  rcases t with ⟨i,j⟩|l
  · apply direct_at (r:=r) hv (he i) (V i) (hV i) _ j
    intro b a
    simpa only [hz,Pi.zero_apply,add_zero] using hc i b a
  · rw [Subsingleton.elim l (0:Fin 1)]
    exact hz

#print axioms fan
end
end RectangularH3.AxisGraph.Split
