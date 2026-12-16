import AxisSplitQuotient

/-! Actual repeated-label stacks on a single simultaneous open. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Module
noncomputable section
variable {I H S P : Type} [Fintype I] [Fintype H] [Fintype S] [Fintype P] [DecidableEq H]
variable {a b d s R : ℕ}

def Feasible (a b : ℕ) (p : P → Fin R) (M : H → P → ℂ) (g : H → S → Fin R) : Prop :=
  ∃ x : Fin R → Fin a → ℂ, ∃ y : Fin R → Fin b → ℂ, GaleDirect (tag g p) (wt M) x y

theorem switch (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) (p : P → Fin R) (M : H → P → ℂ)
    (g : I → H → S → Fin R) (r : H) (h : ∀ i, Feasible a b p M (g i))
    (hsize : (Fintype.card H*s).choose s < Fintype.card I) :
    ∃ i j, i≠j ∧ Feasible a b p M (fun t => if t=r then g j t else g i t) := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let Z := Vars (Fin a) (Fin b) (Fin R) → ℂ
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hG : Contact.Generic (fun z : Z =>
      ∀ i, GaleDirect (tag (g i) p) (wt M) (Xat z) (Yat z)) :=
    Contact.generic_forall (fun i => generic_gale _ _ (h i))
  have hc : Fintype.card (Fin R) ≤ Fintype.card (Fin a)*Fintype.card (Fin b) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨z,hz,hA,hB⟩ := (hG.and ((generic_anchor x y).and (generic_radial hc))).nonempty
  have hW : finrank ℂ (radSpace z)=Fintype.card S*d+s := by
    rw [radSpace_dim z hB,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  have hn (u : Fin R) : d ≤ finrank ℂ (normal z u) := by
    apply normal_dim_ge z u x y (hA u).1 (hA u).2
    simp only [Fintype.card_fin]
    unfold L at hR
    omega
  let K := fun i t => rowK z p (M t) (g i t)
  have hcod (i : I) (t : H) : finrank ℂ (NormalList z p) ≤ finrank ℂ (K i t)+s :=
    row_cost hW hn p (M t) (g i t) (private_direct (hz i) t)
  obtain ⟨i,j,hij,hk⟩ := separate K r hcod (fun i => stack_zero (hz i)) hsize
  refine ⟨i,j,hij,Xat z,Yat z,of_stack (z:=z) ?_ ?_⟩
  · intro t
    by_cases he : t=r
    · rw [if_pos he]; exact private_direct (hz j) t
    · rw [if_neg he]; exact private_direct (hz i) t
  · intro u hu
    apply hk u
    · intro t htr
      simpa only [if_neg htr] using hu t
    · simpa only [if_true] using hu r

theorem permute {p : P → Fin R} {M : H → P → ℂ} {g : H → S → Fin R}
    (h : Feasible a b p M g) (e : Equiv.Perm (Fin R)) (hf : ∀ j, e (p j) = p j) :
    Feasible a b p M (fun i => e ∘ g i) := by
  obtain ⟨x,y,hxy⟩ := h
  have he := gale_relabel (Equiv.refl _) (Equiv.refl _) e.symm hxy
  have ht : e.symm.symm ∘ tag g p = tag (fun i => e ∘ g i) p := by
    funext t
    rcases t with ⟨_,_⟩|j
    · rfl
    · exact hf j
  rw [ht] at he
  exact ⟨_,_,he⟩

#print axioms switch
#print axioms permute
end
end RectangularH3.AxisGraph.Split
