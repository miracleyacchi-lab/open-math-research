import Early39Colour
import Early39Sides

/-!
One private representative per colour, with a distinct pivot
in each of u chosen colours. Transport the actual sparse chart
to the canonical label and row types before any exchanges.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split
noncomputable section
variable {a b R q d s h u : ℕ}

theorem painted_overlap (ha : 4≤ a) (hb : a≤ b) (hq : 2≤ q) (hd : q+1< d)
    (hu : u≤ d+1) (hn : d+1+u≤ b)
    (hL : L a b=d*q+(q+1)) (hR : a*b=R+(L a b+d))
    (hdeal : d*u≤ h*(q+1)) :
    ∃ π : Fin u ↪ Fin R, ∃ M : Fin h → Fin u → ℂ, (Seamed M ∧ Finished d (q+1) M) ∧
    ∃ g : Fin h → Fin (q+1) → Fin R, Good a b π M g := by
  classical
  have hcap : (d+1)*q ≤ b+(a-3) := by rw [Nat.add_mul,one_mul];unfold L at hL;omega
  obtain ⟨l,p,hr,hz,hc⟩ := painted_slots hq hu hn hcap
  obtain ⟨w,t,ht,hseam⟩ := painted_rows (by omega : 0< q+1) hd hu hdeal
  let y (j : Fin u) := l (.inr j)
  let r (g : Fin (d+1)) := l (.inl g)
  let e (i : Fin h) : Fin (q+1) ↪ Fin b :=
    ⟨fun j => r (w i j),fun _ _ eq => (w i).injective (Sum.inl.inj (l.injective eq))⟩
  have he (i : Fin h) (j : Fin (q+1)) (k : Fin u) : e i j≠y k := by
    intro hh
    cases l.injective hh
  have hi (g : Fin (d+1)) (k : Fin u) (hne : p (.inl (y k))≠g) :
      ∃ j, p (.inl (e (t g k) j))=g := by
    obtain ⟨j,hj⟩ := ht g k (fun hx => hne ((hz k).trans hx))
    exact ⟨j,(hr _).trans hj⟩
  obtain ⟨M,hsparse,x,z,hxz⟩ := dyed_chart e y he p t hi hc r
  let f : Fin R ≃ Label p r := Fintype.equivOfCardEq (by
    rw [label_card p r hr,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have hit : (a-3)*(b-1)+a+3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1)+((a-3)+3)+3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a=a-3+3 by omega))
            (congrArg (3 * ·) (show b=b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3≤ a by omega),
          Nat.sub_add_cancel (show 1≤ b by omega)]
    unfold L at hR
    omega)
  let A : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  let π : Fin u ↪ Fin R := ⟨fun j => f.symm (.inl (y j)), by
    intro i j hh
    exact Sum.inr.inj (l.injective (Sum.inl.inj (f.symm.injective hh)))⟩
  let g := fun i t => f.symm (.inl (e i t))
  have heq : f.symm ∘ tag (fun i j => .inl (e i j)) (fun j => .inl (y j)) =
      tag g π := by
    funext t
    rcases t with ⟨_,_⟩|_ <;> rfl
  have H := gale_relabel A (Equiv.refl _) f hxz
  rw [heq] at H
  refine ⟨π,M,hseam M hsparse,g,⟨_,_,H⟩,?_,?_⟩
  · intro i j k hh
    exact (e i).injective (Sum.inl.inj (f.symm.injective hh))
  · intro i t j hh
    exact he i t j (Sum.inl.inj (f.symm.injective hh))


theorem painted_block (ha : 4≤ a) (hb : a≤ b) (hq : 2≤ q) (hd : q+1< d)
    (hu : u≤ d+1) (hn : d+1+u≤ b)
    (hL : L a b=d*q+(q+1)) (hR : a*b=R+(L a b+d))
    (hdeal : d*u≤ h*(q+1))
    (hsize : h*(q+1)+u+toll (h*(q+1)-(u-1)*d)≤ R+1) :
    Block a b R (h*(q+1)+u) h := by
  obtain ⟨π,M,hoff,g,hg⟩ := painted_overlap ha hb hq hd hu hn hL hR hdeal
  have he : L a b+d=Fintype.card (Fin (q+1))*d+(q+1) := by rw [Fintype.card_fin,hL];ring
  simpa only [Fintype.card_fin] using block_side ha hb hR he π.injective hg hoff.1
    (by simpa only [Fintype.card_fin] using hsize)

#print axioms painted_overlap
#print axioms painted_block
end
end RectangularH3.AxisGraph.Many
