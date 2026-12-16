import AxisSplitCover

/-! All single-pivot periods satisfying the explicit label-pool test.
The private groups need not fit in the genuine mark width jointly. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Pivot
noncomputable section

variable {a b c R q h d s : ℕ}

theorem overlap_one (ha : 4≤a) (hd : 3≤d) (hq : 3≤q)
    (hs : 1≤s) (hle : s≤q+1) (he : d=h*s)
    (hL : L a b=d*q+s) (hR : a*b=R+(L a b+d)) (hN : q+1-s+(d+1)≤b) :
    Overlap a b R (q+1) h 1 := by
  classical
  let m := q+1-s
  have hcap : d*q+q ≤ b+(a-3)+m := by unfold L at hL;unfold m;omega
  obtain ⟨l,p,hr,hc⟩ := slot_data hd hq (by omega : m≤q) hN hcap
  let r := fun g => l (.inr g)
  obtain ⟨e,hu,x,y,hxy⟩ := covered (by omega : m+s=q+1) he l p hc
  let f : Fin R ≃ Label p r := Fintype.equivOfCardEq (by
    rw [label_card p r hr,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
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
  let π : Fin 1 ↪ Fin R := ⟨fun _ => f.symm (.inl (r 0)),fun _ _ _ => Subsingleton.elim _ _⟩
  let g := fun i t => f.symm (.inl (e i t))
  have heq : f.symm ∘ tag (fun i j => .inl (e i j)) (fun _ : Fin 1 => .inl (r 0)) =
      tag g π := by
    funext t
    rcases t with ⟨_,_⟩|_ <;> rfl
  have H := gale_relabel A (Equiv.refl _) f hxy
  rw [heq] at H
  refine ⟨π,fun _ _ => 1,g,⟨_,_,H⟩,?_,?_⟩
  · intro i j k hh
    exact (e i).injective (Sum.inl.inj (f.symm.injective hh))
  · intro i t j hh
    exact hu i t (Sum.inl.inj (f.symm.injective hh))

theorem strict_one (h : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤d) (hq : 3≤q) (hs : 2≤s) (hle : s≤q+1) {j : ℕ} (he : d=j*s)
    (hL : L a b=d*q+s) (hpool : j*(q+1)+d.choose s ≤ expected a b c) :
    GridSpan a b c (expected a b c) := by
  have ha := h.first
  have hb := h.ordered₁
  have hj : 0<j := by
    by_contra! hn
    rw [show j=0 by omega,zero_mul] at he
    omega
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hN : q+1-s+(d+1)≤b := by
    have hx : d*q+9=(d-3)*(q-3)+3*(d+q) := by
      conv_lhs => rw [show d=d-3+3 by omega,show q=q-3+3 by omega]
      rw [show d+q=(d-3)+(q-3)+6 by omega]
      ring
    unfold L at hL
    omega
  have H := overlap_one ha hd hq (by omega) hle he hL hR hN
  have hsize : j*(q+1)+1+(j*s).choose s ≤ expected a b c+1 := by rw [← he];omega
  apply strict_overlap h hd (by omega : 2≤q) hE _ hj _ hsize H
  · dsimp
    rw [mul_one,Nat.div_eq_of_lt (Nat.mod_lt _ hj)]
    omega
  · rw [hL];ring
  · rw [← he,mul_one]

#print axioms strict_one
end
end RectangularH3.AxisGraph.Split
