import DirectedHeadSix28
import HeteroReindex26
import BoseCells25

namespace RectangularH3.ShortPencil.Steiner.Directed.Six
open MvPolynomial
noncomputable section

abbrev Ext (n d f : ℕ) :=
    (Fin d × Fin f) ⊕ Label n ⊕ (Bose.Strip (2*n) f ⊕ Bose.Strip (2*n) d)

variable {n d f : ℕ}

def extX (A : Point n ≃ Fin (3*(2*n))) : Ext n d f → Bose.Axis (2*n) d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl l) => headX A Sum.inl l
  | .inr (.inr (.inl (_,q,b))) => two (.inl (Bose.pos q (lo b))) (.inl (Bose.pos q (hi b)))
  | .inr (.inr (.inr (i,_,_))) => e (.inr i)

def extY (A : Point n ≃ Fin (3*(2*n))) : Ext n d f → Bose.Axis (2*n) f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl l) => headY A Sum.inl l
  | .inr (.inr (.inl (j,_,_))) => e (.inr j)
  | .inr (.inr (.inr (_,q,b))) => two (.inl (Bose.pos q (lo b))) (.inl (Bose.pos q (hi b)))

theorem full_cells [NeZero n] (A : Point n ≃ Fin (3*(2*n))) (S : Submodule ℂ (Bose.Axis (2*n) d × Bose.Axis (2*n) f × Fin 3 → ℂ))
    (ownL : ∀ u j, cell (.inl u) j (moment u) ∈ S)
    (ownR : ∀ i v, cell i (.inl v) (moment v) ∈ S)
    (ownD : ∀ u w, cell (.inl u) (.inl u) w ∈ S)
    (outside : ∀ i w, ten (extX A i) (extY A i) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  rintro (i|i) (j|j) w
  · exact full_head A S Sum.inl Sum.inl ownL ownR ownD
      (fun l w => outside (.inr (.inl l)) w) i j w
  · obtain ⟨q,p,rfl⟩ := Bose.pos_cover i
    apply chain_all S (fun k => .inl (Bose.pos q k)) (fun _ => .inr j) (Bose.pos q)
      (Bose.pos_inj q) (fun _ => ownL _ _) _ p
    intro b z
    convert outside (.inr (.inr (.inl (j,q,b)))) z using 1
    funext y
    simp only [extX,extY,two,cell,ten,Pi.add_apply]
    ring
  · obtain ⟨q,p,rfl⟩ := Bose.pos_cover j
    apply chain_all S (fun _ => .inr i) (fun k => .inl (Bose.pos q k)) (Bose.pos q)
      (Bose.pos_inj q) (fun _ => ownR _ _) _ p
    intro b z
    convert outside (.inr (.inr (.inr (i,q,b)))) z using 1
    funext y
    simp only [extX,extY,two,cell,ten,Pi.add_apply]
    ring
  · exact outside (.inl (i,j)) w

theorem ext_card {n : ℕ} (hn : 0<n) (d f : ℕ) :
    3*(Fintype.card (Ext n d f)+3*(2*n))+
      3*(2*n)*L (3*(2*n)+d) (3*(2*n)+f) = 3*((3*(2*n)+d)*(3*(2*n)+f)) := by
  have hL : L (3*(2*n)+d) (3*(2*n)+f)=2*(3*(2*n)-1)+d+f := by unfold L; omega
  have hbudget : 3*(Fintype.card (Label n))=3*(2*n)*(3*(2*n)-1) := by
    simpa only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm 4 n] using total_budget hn
  rw [hL]
  calc
    _ = 3*(d*f+2*(2*n)*(d+f)+3*(2*n))+3*(Fintype.card (Label n))+3*(2*n)*(2*(3*(2*n)-1)+d+f) := by
      simp only [Ext,Bose.Strip,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      ring
    _ = 3*(3*(2*n))*(3*(2*n)-1+1)+3*(d*f+3*(2*n)*(d+f)) := by rw [hbudget]; ring
    _ = _ := by rw [show 3*(2*n)-1+1=3*(2*n) by omega]; ring

theorem six_local {n a b r : ℕ} (hn : 0<n) (ha : 3*(2*n)≤a) (hb : 3*(2*n)≤b)
    (hcost : 3*(a*b)≤3*r+3*(2*n)*L a b) (q : Fin (3*(2*n)) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  classical
  let : NeZero n := ⟨by omega⟩
  let O : Point n ≃ Fin (3*(2*n)) := Fintype.equivFinOfCardEq (card_points n)
  let d := a-3*(2*n)
  let f := b-3*(2*n)
  have hA : 3*(2*n)+d=a := Nat.add_sub_of_le ha
  have hB : 3*(2*n)+f=b := Nat.add_sub_of_le hb
  let A : Bose.Axis (2*n) d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simpa only [Bose.Axis,Fintype.card_sum,Fintype.card_fin] using hA)
  let B : Bose.Axis (2*n) f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simpa only [Bose.Axis,Fintype.card_sum,Fintype.card_fin] using hB)
  have hbound : Fintype.card (Ext n d f) ≤ r-Fintype.card (Fin (3*(2*n))) := by
    have H := ext_card hn d f
    rw [hA,hB] at H
    rw [Fintype.card_fin]
    omega
  exact Hetero.reindex_local A B q moment <|
    Hetero.slice q moment Sum.inl Sum.inl (extX O) (extY O) hbound (full_cells O)

#print axioms full_cells
#print axioms ext_card
#print axioms six_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Six
