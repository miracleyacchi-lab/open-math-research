import PencilWideCells
import ContactOpen

namespace RectangularH3.ShortPencil.Wide
open MvPolynomial
noncomputable section
open scoped BigOperators

abbrev Var (s d m k r : ℕ) := Fin r × (Axis s d ⊕ ColAxis s d m k)
abbrev Col (s d m k r : ℕ) := (Head s × (Axis s d ⊕ ColAxis s d m k)) ⊕ (Fin r × Bool)
abbrev Row (s d m k : ℕ) := Axis s d × ColAxis s d m k × Bool

def localMatrix {s d m k r : ℕ} (q : Head s ↪ Fin r) :
    Matrix (Row s d m k) (Col s d m k r) (MvPolynomial (Var s d m k r) ℂ)
  | (i,j,w), .inl (k,.inl u) => if i=u then X (q k,.inr j)*C (pencil k w) else 0
  | (i,j,w), .inl (k,.inr v) => if j=v then X (q k,.inl i)*C (pencil k w) else 0
  | (i,j,w), .inr (k,l) => if w=l then X (k,.inl i)*X (k,.inr j) else 0

theorem all_of_cells {s d m k : ℕ} (S : Submodule ℂ (Row s d m k → ℂ))
    (H : ∀ i j w, cell i j w ∈ S) : S=⊤ := by
  apply top_unique
  intro v _
  have h : v = ∑ i : Axis s d, ∑ j : ColAxis s d m k, cell i j (fun w => v (i,j,w)) := by
    funext p
    simp only [cell,ten,e,Finset.sum_apply,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,
      mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [h]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => H i j _

theorem col_range {I J : Type*} [Fintype J] (M : Matrix I J ℂ) (j : J) :
    M.col j ∈ M.mulVecLin.range := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨j,rfl⟩

def need (s d m k : ℕ) :=
  d*(2*s+1+d)+(d+s)*(2*m+k)+m+k

theorem slice {s d m k r : ℕ} (hs : 0<s) (q : Head s ↪ Fin r)
    (hr : need s d m k ≤ r-(2*s+1)) :
    ∃ p : Var s d m k r → ℂ, Function.Surjective ((localMatrix q).map (eval p)).mulVec := by
  classical
  let Free := ((Set.range q)ᶜ : Set (Fin r))
  have hcard : Fintype.card (More s d m k) ≤ Fintype.card Free := by
    simp only [More,Ext,Extra,Free,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_compl_set,Fintype.card_range]
    apply le_trans _ hr
    unfold need
    exact le_of_eq (by ring)
  obtain ⟨f⟩ : Nonempty (More s d m k ↪ Free) := Function.Embedding.nonempty_of_card_le hcard
  let a := f.trans (Function.Embedding.subtype (· ∈ Free))
  let patt (i : More s d m k) (v : Axis s d ⊕ ColAxis s d m k) : ℂ := v.elim (xx i) (yy i)
  let own (i : Head s) (v : Axis s d ⊕ ColAxis s d m k) : ℂ := v.elim (e (.inl i)) (e (.inl (.inl i)))
  let u := Function.extend q own (Function.extend a patt (fun _ _ => 0))
  have hown (i : Head s) : u (q i)=own i := q.injective.extend_apply _ _ _
  have hpatt (i : More s d m k) : u (a i)=patt i := by
    unfold u
    have hfree : a i ∉ Set.range q := (f i).property
    rw [Function.extend_apply' _ _ _ hfree]
    exact a.injective.extend_apply _ _ _
  let p : Var s d m k r → ℂ := fun k => u k.1 k.2
  let M := (localMatrix (d:=d) q).map (eval p)
  let S := M.mulVecLin.range
  have left (i : Head s) (j : ColAxis s d m k) : cell (.inl i) j (pencil i) ∈ S := by
    convert col_range M (.inl (i,.inr j)) using 1
    funext ⟨i',j',l⟩
    simp only [M,Matrix.col_apply,Matrix.map_apply,localMatrix,apply_ite,map_mul,
      map_zero,eval_X,eval_C,p,hown,own,Sum.elim_inl,cell,ten,e]
    split <;> simp
  have right (i : Axis s d) (j : Head s) : cell i (.inl (.inl j)) (pencil j) ∈ S := by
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
  have diag (i : Head s) (w : Bool → ℂ) : cell (.inl i) (.inl (.inl i)) w ∈ S := by
    simpa only [cell,p,hown,own,Sum.elim_inl,Sum.elim_inr] using ordinary (q i) w
  have ext (i : More s d m k) (w : Bool → ℂ) : ten (xx i) (yy i) w ∈ S := by
    simpa only [p,hpatt,patt,Sum.elim_inl,Sum.elim_inr] using ordinary (a i) w
  have h := all_of_cells S (all_wide_cells hs S left right diag ext)
  exact ⟨p,LinearMap.range_eq_top.mp h⟩

#print axioms slice
end
end RectangularH3.ShortPencil.Wide
