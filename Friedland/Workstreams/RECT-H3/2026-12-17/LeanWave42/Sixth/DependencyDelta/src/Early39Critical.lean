import Early39Joint
import AxisPivotGrid
import Mathlib.Data.Nat.Choose.Basic

/-! Actual overlap for integral or truncated periods. -/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split
noncomputable section
variable {a b R q d s h u : ℕ}

theorem overlap_by_incidence (ha : 4≤a) (hb : a≤b) (hd : 3≤d)
    (hs : 2≤s) (hq : 3≤q) (hqs : s≤q+1) (huq : u≤q)
    (hL : L a b=d*q+s) (hR : a*b=R+(L a b+d))
    (hu : 0<u) (hle : u≤s)
    (f : Fin h → Fin s ↪ Fin d) (marks : Fin d → Fin u ↪ Fin h)
    (hit : ∀ g t, ∃ j, f (marks g t) j=g) :
    ∃ π : Fin u ↪ Fin R, ∃ M : Fin h → Fin u → ℂ,
    (∀ i j, (∀ g, marks g j≠i) → M i j=0) ∧
    ∃ g : Fin h → Fin (q+1) → Fin R, Good a b π M g := by
  classical
  let m := q+1-s
  have hm : m+s=q+1 := by unfold m;omega
  have hN : m+(d+u)≤b := by
    have hw : d*q+9=(d-3)*(q-3)+3*(d+q) := by
      conv_lhs => rw [show d=d-3+3 by omega,show q=q-3+3 by omega]
      rw [show d+q=(d-3)+(q-3)+6 by omega]
      ring
    unfold L at hL
    omega
  have hcap : d*q+q ≤ b+(a-3)+m := by unfold L at hL;omega
  obtain ⟨l,p,hr,hz,hc⟩ := palette hd hq (by omega : m<q) huq hN hcap
  let y (j : Fin u) := l (.inr (.inr j))
  let r : Fin (d+1) → Fin b := Fin.cases (y ⟨0,hu⟩) (fun g => l (.inr (.inl g)))
  have hr' : ∀ g, p (.inl (r g))=g := by
    intro g
    cases g using Fin.cases with
    | zero => exact hz _
    | succ g => exact hr g
  obtain ⟨e,he,M,hsparse,x,z,hxz⟩ := actual hm f marks hit l p hr hz hc r
  let f : Fin R ≃ Label p r := Fintype.equivOfCardEq (by
    rw [label_card p r hr',Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have hit : (a-3)*(b-1)+a+3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1)+((a-3)+3)+3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a=a-3+3 by omega))
            (congrArg (3 * ·) (show b=b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3≤a by omega),
          Nat.sub_add_cancel (show 1≤b by omega)]
    unfold L at hR
    omega)
  let A : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  let π : Fin u ↪ Fin R := ⟨fun j => f.symm (.inl (y j)), by
    intro i j hh
    exact Sum.inr.inj (Sum.inr.inj (l.injective (Sum.inl.inj (f.symm.injective hh))))⟩
  let g := fun i t => f.symm (.inl (e i t))
  have heq : f.symm ∘ tag (fun i j => .inl (e i j)) (fun j => .inl (y j)) =
      tag g π := by
    funext t
    rcases t with ⟨_,_⟩|_ <;> rfl
  have H := gale_relabel A (Equiv.refl _) f hxz
  rw [heq] at H
  refine ⟨π,M,hsparse,g,⟨_,_,H⟩,?_,?_⟩
  · intro i j k hh
    exact (e i).injective (Sum.inl.inj (f.symm.injective hh))
  · intro i t j hh
    exact he i t j (Sum.inl.inj (f.symm.injective hh))

theorem overlap (ha : 4≤a) (hb : a≤b) (hd : 3≤d)
    (hs : 2≤s) (hsd : s≤d) (hq : 3≤q) (hqs : s≤q+1) (huq : u≤q)
    (hL : L a b=d*q+s) (hR : a*b=R+(L a b+d))
    (hu : 0<u) (hle : u≤s) (hdeal : d*u≤h*s) :
    Overlap a b R (q+1) h u := by
  obtain ⟨f,a,hf⟩ := deal (by omega : 0<s) hsd hdeal
  obtain ⟨π,M,_,g,hg⟩ := overlap_by_incidence ha hb hd hs hq hqs huq hL hR hu hle f a hf
  exact ⟨π,M,g,hg⟩

#print axioms overlap_by_incidence
#print axioms overlap
end
end RectangularH3.AxisGraph.Many

/-! General multi-pivot criterion, including every actual residual row
rather than just periods or budgets. -/
namespace RectangularH3.AxisGraph.Many
open Split
variable {a b c d s h u q : ℕ}

theorem strict_many (H : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤d) (hs : 2≤s) (hsd : s≤d) (hq : 3≤q) (hqs : s≤q+1) (huq : u≤q) (hL : L a b=d*q+s)
    (hh : 0<h) (hu : 0<u) (hle : u≤s) (hper : h*s=d*u)
    (hsize : h*(q+1)+u+(h*s).choose s ≤ expected a b c+1) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have full := overlap ha hb hd hs hsd hq hqs huq hL hR hu hle hper.ge
  apply strict_overlap H hd (by omega : 2≤q) hE _ hh hper hsize full
  · dsimp
    let j := (expected a b c-c)%h
    intro hv
    have hj : j≤h := (Nat.mod_lt _ hh).le
    have hvu : j*u/h≤u := by
      calc
        _ ≤ h*u/h := Nat.div_le_div_right (Nat.mul_le_mul_right u hj)
        _ = _ := Nat.mul_div_cancel_left _ hh
    have hdv : d*(j*u/h)≤j*s := by
      apply Nat.le_of_mul_le_mul_left _ hh
      calc
        _ = d*(h*(j*u/h)) := by ring
        _ ≤ d*(j*u) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        _ = j*(d*u) := by ring
        _ = _ := by rw [← hper];ring
    exact overlap ha hb hd hs hsd hq hqs (hvu.trans huq) hL hR hv (hvu.trans hle) hdv
  · rw [hL];ring

#print axioms strict_many
end RectangularH3.AxisGraph.Many

/-!
One absolute, explicit sufficient width for each excess. This theorem
does not fix the first axis: once L is large enough it covers all
aspect ratios including b=a. The sharper area threshold is retained.
-/
namespace RectangularH3.AxisGraph.Many
variable {a b c d : ℕ}

private theorem grow_bottom {n i j : ℕ} (h : i≤j) (hj : j≤n/2) :
    n.choose i≤n.choose j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (Nat.choose_le_succ_of_lt_half_left hj)

def bill (d : ℕ) := (d*(d-1)).choose (d-1)

theorem area (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤d)
    (hL : d*(d+1)≤L a b)
    (harea : 2*(L a b+d)+bill d≤a*b+1) :
    GridSpan a b c (expected a b c) := by
  let q := L a b/d
  let s := L a b%d
  have hs : s<d := Nat.mod_lt _ (by omega)
  have hq : d+1≤q := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr
    (by rwa [Nat.mul_comm])
  have he : L a b=d*q+s := (Nat.mod_add_div (L a b) d).symm.trans (Nat.add_comm _ _)
  by_cases hz : s=0
  · have hl : d<L a b := by
      have := Nat.mul_le_mul_left d (show 2≤d+1 by omega)
      omega
    exact strict_dvd H hd hE hl ⟨q,by omega⟩
  by_cases ho : s=1
  · exact Pivot.strict_pivot H hE hd (by omega : 3≤q) (by omega)
  have upper : (d*s).choose s≤bill d := by
    have hb := Nat.mul_le_mul_right (d-1) (show 2≤d by omega)
    exact (Nat.choose_le_choose s (Nat.mul_le_mul_left d (by omega : s≤d-1))).trans
      (grow_bottom (by omega : s≤d-1) (by omega))
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  apply strict_many H hE hd (by omega : 2≤s) hs.le (by omega : 3≤q) (by omega : s≤q+1) (by omega : s≤q)
    he (by omega : 0<d) (by omega : 0<s) le_rfl rfl
  rw [Nat.mul_add,mul_one]
  omega

theorem rectangle (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤d)
    (hL : d*(d+1)≤L a b)
    (harea : 2*d+bill d≤(a-2)*(b-2)+1) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hx : (a-2)*(b-2)+2*L a b=a*b := by
    have hl : L a b=(a-2)+(b-2)+2 := by unfold L;omega
    calc
      _ = (a-2+2)*(b-2+2) := by rw [hl];ring
      _ = _ := by rw [Nat.sub_add_cancel (show 2≤a by omega),
        Nat.sub_add_cancel (show 2≤b by omega)]
  exact area H hE hd hL (by omega)

theorem long (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤d)
    (hL : d*(d+1)≤L a b)
    (hw : bill d+2*d+7≤2*L a b) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hx : 4*a+4*b≤a*b+16 := by
    have hz := Nat.mul_le_mul_right (b-4) ha
    rw [Nat.mul_sub,Nat.mul_sub] at hz
    have hy := Nat.mul_le_mul_left a (show 4≤b by omega)
    omega
  apply area H hE hd hL
  unfold L at hw ⊢
  omega

#print axioms area
#print axioms rectangle
#print axioms long
end RectangularH3.AxisGraph.Many
