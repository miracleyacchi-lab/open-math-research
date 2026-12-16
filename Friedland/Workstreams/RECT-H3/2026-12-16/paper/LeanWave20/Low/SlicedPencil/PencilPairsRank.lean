import PencilPairsLocal
import ContactOpen

namespace RectangularH3.ShortPencil
open MvPolynomial
noncomputable section
open scoped BigOperators

abbrev Var (s d r : ℕ) := Fin r × (Axis s d ⊕ Axis s d)
abbrev Col (s d r : ℕ) := (Head s × (Axis s d ⊕ Axis s d)) ⊕ (Fin r × Bool)
abbrev Row (s d : ℕ) := Axis s d × Axis s d × Bool

def localMatrix {s d r : ℕ} (q : Head s ↪ Fin r) :
    Matrix (Row s d) (Col s d r) (MvPolynomial (Var s d r) ℂ)
  | (i,j,w), .inl (k,.inl u) => if i=u then X (q k,.inr j)*C (pencil k w) else 0
  | (i,j,w), .inl (k,.inr v) => if j=v then X (q k,.inl i)*C (pencil k w) else 0
  | (i,j,w), .inr (k,l) => if w=l then X (k,.inl i)*X (k,.inr j) else 0

theorem all_of_cells {s d : ℕ} (S : Submodule ℂ (Row s d → ℂ))
    (H : ∀ i j w, cell i j w ∈ S) : S=⊤ := by
  apply top_unique
  intro v _
  have h : v = ∑ i : Axis s d, ∑ j : Axis s d, cell i j (fun w => v (i,j,w)) := by
    funext p; rcases p with ⟨u|u,v|v,w⟩ <;>
      simp [cell,ten,e,Finset.sum_apply,ite_mul,mul_ite]
  rw [h]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => H i j _

theorem col_range {I J : Type*} [Fintype J] (M : Matrix I J ℂ) (j : J) :
    M.col j ∈ M.mulVecLin.range := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem slice {s d r : ℕ} (hs : 0<s) (q : Head s ↪ Fin r)
    (hr : d*(2*s+1+d) ≤ r-(2*s+1)) :
    ∃ p : Var s d r → ℂ, Function.Surjective ((localMatrix q).map (eval p)).mulVec := by
  classical
  let Free := ((Set.range q)ᶜ : Set (Fin r))
  have hcard : Fintype.card (Ext s d) ≤ Fintype.card Free := by
    simp only [Ext,Free,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_compl_set,Fintype.card_range]
    simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Head] using hr
  obtain ⟨f⟩ : Nonempty (Ext s d ↪ Free) := Function.Embedding.nonempty_of_card_le hcard
  let a := f.trans (Function.Embedding.subtype (· ∈ Free))
  let patt (i : Ext s d) (v : Axis s d ⊕ Axis s d) : ℂ := v.elim (xPattern i) (yPattern i)
  let own (i : Head s) (v : Axis s d ⊕ Axis s d) : ℂ := v.elim (e (.inl i)) (e (.inl i))
  let u := Function.extend q own (Function.extend a patt (fun _ _ => 0))
  have hown (i : Head s) : u (q i)=own i := q.injective.extend_apply _ _ _
  have hpatt (i : Ext s d) : u (a i)=patt i := by
    unfold u
    have hfree : a i ∉ Set.range q := (f i).property
    rw [Function.extend_apply' _ _ _ hfree]
    exact a.injective.extend_apply _ _ _
  let p : Var s d r → ℂ := fun k => u k.1 k.2
  let M := (localMatrix (d:=d) q).map (eval p)
  let S := M.mulVecLin.range
  have left (i : Head s) (j : Axis s d) : cell (.inl i) j (pencil i) ∈ S := by
    convert col_range M (.inl (i,.inr j)) using 1
    funext ⟨i',j',l⟩
    simp only [M,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_mul,
      map_zero,eval_X,eval_C,p,hown,own,Sum.elim_inl,cell,ten,e]
    split <;> simp
  have right (i : Axis s d) (j : Head s) : cell i (.inl j) (pencil j) ∈ S := by
    convert col_range M (.inl (j,.inl i)) using 1
    funext ⟨i',j',l⟩
    simp only [M,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_mul,
      map_zero,eval_X,eval_C,p,hown,own,Sum.elim_inr,cell,ten,e]
    split <;> simp
  have ordinary (k : Fin r) (w : Bool → ℂ) :
      ten (fun i => p (k,.inl i)) (fun j => p (k,.inr j)) w ∈ S := by
    have H : ten (fun i => p (k,.inl i)) (fun j => p (k,.inr j)) w =
        ∑ l : Bool, w l • M.col (.inr (k,l)) := by
      funext ⟨i,j,l⟩
      cases l <;> simp [ten,M,localMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [H]
    exact S.sum_mem fun _ _ => S.smul_mem _ (col_range _ _)
  have diag (i : Head s) (w : Bool → ℂ) : cell (.inl i) (.inl i) w ∈ S := by
    simpa only [cell,p,hown,own,Sum.elim_inl,Sum.elim_inr] using ordinary (q i) w
  have ext (i : Ext s d) (w : Bool → ℂ) : ten (xPattern i) (yPattern i) w ∈ S := by
    simpa only [p,hpatt,patt,Sum.elim_inl,Sum.elim_inr] using ordinary (a i) w
  have h := all_of_cells S (all_cells hs S left right diag ext)
  exact ⟨p,LinearMap.range_eq_top.mp h⟩

#print axioms slice
end
end RectangularH3.ShortPencil
