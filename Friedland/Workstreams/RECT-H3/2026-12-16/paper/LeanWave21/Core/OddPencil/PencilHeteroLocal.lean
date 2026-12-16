import PencilWideRank
import PencilPairsRank

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

abbrev Var (I J : Type*) (r : ℕ) := Fin r × (I ⊕ J)
abbrev Col (I J W O : Type*) (r : ℕ) := (O × (I ⊕ J)) ⊕ (Fin r × W)
abbrev Row (I J W : Type*) := I × J × W

variable {I J W O F : Type*} {r : ℕ}

def matrix [DecidableEq I] [DecidableEq J] [DecidableEq W] (q : O ↪ Fin r)
    (z : O → W → ℂ) : Matrix (Row I J W) (Col I J W O r) (MvPolynomial (Var I J r) ℂ)
  | (i,j,w), .inl (k,.inl u) => if i=u then X (q k,.inr j)*C (z k w) else 0
  | (i,j,w), .inl (k,.inr v) => if j=v then X (q k,.inl i)*C (z k w) else 0
  | (i,j,w), .inr (k,l) => if w=l then X (k,.inl i)*X (k,.inr j) else 0

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem all_of_cells (S : Submodule ℂ (Row I J W → ℂ))
    (H : ∀ i j w, cell i j w ∈ S) : S=⊤ := by
  apply top_unique
  intro v _
  have h : v = ∑ i : I, ∑ j : J, cell i j (fun w => v (i,j,w)) := by
    funext p
    simp only [cell,ten,e,Finset.sum_apply,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,
      mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [h]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => H i j _

/-- Construct a full-rank specialization from actual owner and exterior
products. The assembly proof is about this very set of vectors. -/
theorem slice [Fintype W] [DecidableEq W] [Fintype O] [Fintype F]
    (q : O ↪ Fin r) (z : O → W → ℂ)
    (x₀ : O → I) (y₀ : O → J) (x₁ : F → I → ℂ) (y₁ : F → J → ℂ)
    (hcard : Fintype.card F≤r-Fintype.card O)
    (assemble : ∀ S : Submodule ℂ (Row I J W → ℂ),
      (∀ k j, cell (x₀ k) j (z k) ∈ S) →
      (∀ i k, cell i (y₀ k) (z k) ∈ S) →
      (∀ k w, cell (x₀ k) (y₀ k) w ∈ S) →
      (∀ k w, ten (x₁ k) (y₁ k) w ∈ S) →
      ∀ i j w, cell i j w ∈ S) :
    ∃ p : Var I J r → ℂ, Function.Surjective ((matrix q z).map (eval p)).mulVec := by
  classical
  let Free := ((Set.range q)ᶜ : Set (Fin r))
  have hf : Fintype.card F≤Fintype.card Free := by
    simpa only [Free,Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin] using hcard
  obtain ⟨f⟩ : Nonempty (F ↪ Free) := Function.Embedding.nonempty_of_card_le hf
  let a := f.trans (Function.Embedding.subtype (· ∈ Free))
  let patt (k : F) (v : I ⊕ J) : ℂ := v.elim (x₁ k) (y₁ k)
  let own (k : O) (v : I ⊕ J) : ℂ := v.elim (e (x₀ k)) (e (y₀ k))
  let u := Function.extend q own (Function.extend a patt (fun _ _ => 0))
  have hown (k : O) : u (q k)=own k := q.injective.extend_apply _ _ _
  have hpatt (k : F) : u (a k)=patt k := by
    unfold u
    have hfree : a k ∉ Set.range q := (f k).property
    rw [Function.extend_apply' _ _ _ hfree]
    exact a.injective.extend_apply _ _ _
  let p : Var I J r → ℂ := fun k => u k.1 k.2
  let M := (matrix q z).map (eval p)
  let S := M.mulVecLin.range
  have left (i : O) (j : J) : cell (x₀ i) j (z i) ∈ S := by
    convert col_range M (.inl (i,.inr j)) using 1
    funext ⟨i',j',l⟩
    simp only [M,Matrix.col_apply,Matrix.map_apply,matrix,apply_ite,map_mul,
      map_zero,eval_X,eval_C,p,hown,own,Sum.elim_inl,cell,ten,e]
    split <;> simp
  have right (i : I) (j : O) : cell i (y₀ j) (z j) ∈ S := by
    convert col_range M (.inl (j,.inl i)) using 1
    funext ⟨i',j',l⟩
    simp only [M,Matrix.col_apply,Matrix.map_apply,matrix,apply_ite,map_mul,
      map_zero,eval_X,eval_C,p,hown,own,Sum.elim_inr,cell,ten,e]
    split <;> simp
  have ordinary (k : Fin r) (w : W → ℂ) :
      ten (fun i => p (k,.inl i)) (fun j => p (k,.inr j)) w ∈ S := by
    have H : ten (fun i => p (k,.inl i)) (fun j => p (k,.inr j)) w =
        ∑ l : W, w l • M.col (.inr (k,l)) := by
      funext ⟨i,j,l⟩
      simp only [ten,M,Matrix.col_apply,Matrix.map_apply,matrix,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,apply_ite,map_zero,map_mul,eval_X,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      ring
    rw [H]
    exact S.sum_mem fun _ _ => S.smul_mem _ (col_range _ _)
  have diag (i : O) (w : W → ℂ) : cell (x₀ i) (y₀ i) w ∈ S := by
    simpa only [cell,p,hown,own,Sum.elim_inl,Sum.elim_inr] using ordinary (q i) w
  have ext (i : F) (w : W → ℂ) : ten (x₁ i) (y₁ i) w ∈ S := by
    simpa only [p,hpatt,patt,Sum.elim_inl,Sum.elim_inr] using ordinary (a i) w
  exact ⟨p,LinearMap.range_eq_top.mp (all_of_cells S (assemble S left right diag ext))⟩

#print axioms slice
end
end RectangularH3.ShortPencil.Hetero
