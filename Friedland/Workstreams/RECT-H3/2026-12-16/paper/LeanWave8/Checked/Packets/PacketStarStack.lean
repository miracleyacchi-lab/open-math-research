import PacketStarFill
import PacketBinFull

/-!
# A surjective donor/full stack and a kernel with all requested markers
-/
namespace RectangularH3.Packet.Star
open Matrix Bin

noncomputable section

variable {m k b n r : ℕ} {t : Fin m → ℂ}

abbrev Two (m : ℕ) := Fin m ⊕ Fin m

def pile {R : Type*} (src full : Fin m → Fin r) (y : Fin r → Fin b → R) :
    Matrix (Fin b) (Two m) R :=
  Matrix.of fun p j => y (Sum.elim src full j) p

theorem pile_sum (src full : Fin m → Fin r) (y : ListOf r b) (w : Two m → ℂ) :
    (pile src full y).mulVec w = ∑ i, w (.inl i) • y (src i) +
      ∑ i, w (.inr i) • y (full i) := by
  funext p
  simp only [Matrix.mulVec_apply_eq_sum,Two,Fintype.sum_sum_type,pile,Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

variable (E : Fin m ⊕ Fin k ≃ Fin b) (Y : Matrix (Fin m) (Fin k) ℂ)
    (src full : Fin m → Fin r) (y : ListOf r b)

theorem pile_tail (hs : ∀ i, y (src i) = donor E i)
    (hf : ∀ i, y (full i) = graph E (Y.row) i) (w : Fin m → ℂ) :
    (pile src full y).mulVec (Sum.elim w (-w)) = tailLabel E (vecMul w Y) := by
  rw [pile_sum]
  simp only [Sum.elim_inl,Sum.elim_inr,hs,hf,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib]
  simp only [graph,smul_sub,Finset.sum_sub_distrib,← sub_eq_add_neg,sub_sub_cancel]
  funext p
  obtain ⟨l,rfl⟩ := E.surjective p
  cases l with
  | inl i => simp [Finset.sum_apply,tailLabel]
  | inr j =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tailLabel,E.symm_apply_apply,
      Sum.elim_inr]
    rfl

theorem pile_onto (hs : ∀ i, y (src i) = donor E i)
    (hf : ∀ i, y (full i) = graph E Y.row i) (hr : Function.Surjective Y.vecMul) :
    Function.Surjective (pile src full y).mulVec := by
  intro v
  let w : Fin m → ℂ := fun i => v (E (.inl i))
  obtain ⟨u,hu⟩ := hr (fun j => v (E (.inr j)))
  change vecMul u Y = _ at hu
  refine ⟨Sum.elim w 0 + Sum.elim u (-u),?_⟩
  rw [Matrix.mulVec_add,pile_tail E Y src full y hs hf,hu,pile_sum]
  funext p
  obtain ⟨l,rfl⟩ := E.surjective p
  cases l <;> simp [Finset.sum_apply,hs,tailLabel,donor,E.injective.eq_iff,w]

variable (L : Bin.Layout m n) (M : Markers t)

def mark (j : Fin n) : Fin m → ℂ :=
  if j=L.ord then 0 else moments t M.weights (L.A j)

def seed : Matrix (Two m) (Fin n) ℂ :=
  Matrix.of fun i j => Sum.elim (mark L M j) (-(mark L M j)) i

theorem donor_matrix (hk : 0<k) (h : k+(n-1)≤m) :
    ∃ Y : Matrix (Fin m) (Fin k) ℂ,
      Function.Surjective Y.vecMul ∧ ∀ j, vecMul (mark L M j) Y = 0 := by
  obtain ⟨U,_,hi,hw⟩ := full_stack L M (show k-1+n≤m by have := L.ord.isLt; omega)
  let e : Fin k ≃ Option (Fin (k-1)) := Fintype.equivOfCardEq
    (by simp only [Fintype.card_option,Fintype.card_fin]; omega)
  let Y := U.submatrix id e
  have hy (w : Fin m → ℂ) (j : Fin k) : vecMul w Y j = vecMul w U (e j) := rfl
  refine ⟨Y,?_,?_⟩
  · intro v
    obtain ⟨w,hh⟩ := onto_dual U hi (v ∘ e.symm)
    refine ⟨w,?_⟩
    funext j
    change vecMul w Y j = _
    change vecMul w U = _ at hh
    rw [hy,hh,Function.comp_apply,e.symm_apply_apply]
  intro j
  by_cases hj : j=L.ord
  · simp [mark,hj]
  funext l
  rw [hy,mark,if_neg hj,hw _ hj]
  rfl

theorem pile_kills (hs : ∀ i, y (src i) = donor E i)
    (hf : ∀ i, y (full i) = graph E Y.row i)
    (hw : ∀ j, vecMul (mark L M j) Y = 0) :
    pile src full y * seed L M = 0 := by
  ext p j
  have ht := pile_tail E Y src full y hs hf (mark L M j)
  rw [hw] at ht
  change ((pile src full y).mulVec (Sum.elim (mark L M j) (-(mark L M j)))) p = 0
  rw [ht]
  simp only [tailLabel]
  cases E.symm p <;> rfl

end
#print axioms donor_matrix
#print axioms pile_onto
#print axioms pile_kills
end RectangularH3.Packet.Star
