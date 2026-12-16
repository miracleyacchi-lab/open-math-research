import ProjectiveWitness

/-!
PROJECTIVE_RECORD §1.  Enforce the prescribed first k coordinate marks;
the remaining mark coordinates and the projection matrix are free.
-/
namespace RectangularH3.Projective
open Matrix
noncomputable section

theorem extra_budget {k t u d : ℕ}
    (h : (k+u)*d+1 ≤ (k+t)*(d+1)) : (u-t)*d + 1 ≤ k+t := by
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul] at h
  rw [Nat.sub_mul]
  by_cases hz : k+t=0
  · have hk : k=0 := by omega
    have ht : t=0 := by omega
    simp [hk,ht] at h
  omega

variable {K A T U D I J : Type*} [Field K]

/-- Relabel the projected coordinates. -/
theorem Interpolates.reindex [Fintype J] {O : Type*} {F : Matrix D J K}
    {x : I → J → K} (h : Interpolates F x) (e : O ≃ D) :
    Interpolates (of fun i j => F (e i) j) x := by
  intro y
  obtain ⟨B,s,hs⟩ := h (fun i d => y i (e.symm d))
  refine ⟨of fun i j => B (e i) j,s,fun i d => ?_⟩
  simpa only [Equiv.symm_apply_apply,Matrix.mulVec_apply_eq_sum,Matrix.of_apply] using hs i (e d)

variable [DecidableEq A] [DecidableEq T]
/-- Coordinate anchors followed by the freely variable owners. -/
def anchored (x : U → A ⊕ T → K) : A ⊕ U → A ⊕ T → K :=
  Sum.elim (fun a => Pi.single (.inl a) 1) x

variable [Fintype A] [Fintype T] [Fintype U] [Fintype D]

/-- Sharp numerical condition n(d−1) ≤ a'd−1 for k anchors and u owners,
where n=k+u, a'=k+t. Includes u≤t and d=1 without a separate argument. -/
theorem anchored_witness (K A T U D : Type*) [Field K]
    [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T] [Fintype U] [Fintype D]
    (hd : 1 ≤ Fintype.card D)
    (hc : (Fintype.card A+Fintype.card U)*(Fintype.card D-1)+1 ≤
      (Fintype.card A+Fintype.card T)*Fintype.card D) :
    ∃ F : Matrix D (A ⊕ T) K, ∃ x : U → A ⊕ T → K, Interpolates F (anchored x) := by
  classical
  let V := Fin (Fintype.card U - Fintype.card T)
  let B := Fin (Fintype.card D - 1)
  have he : Fintype.card (Option (V × B)) ≤ Fintype.card (A ⊕ T) := by
    simp only [V,B,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    apply extra_budget
    rwa [Nat.sub_add_cancel hd]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨F,hF⟩ := coordinate_interpolation K e
  have hg : Fintype.card U ≤ Fintype.card (T ⊕ V) := by
    simp only [V,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hg
  let l : A ⊕ U ↪ (A ⊕ T) ⊕ V :=
    ((Function.Embedding.refl A).sumMap g).trans (Equiv.sumAssoc A T V).symm.toEmbedding
  let d : D ≃ Option B := Fintype.equivOfCardEq (by
    simp only [B,Fintype.card_option,Fintype.card_fin,Nat.sub_add_cancel hd])
  let x : U → A ⊕ T → K := fun u => marks e (l (.inr u))
  have eq : anchored x = marks e ∘ l := by
    funext i
    cases i <;> rfl
  refine ⟨of (fun i j => F (d i) j),x,?_⟩
  rw [eq]
  exact (hF.restrict l).reindex d

#print axioms anchored_witness
end
end RectangularH3.Projective
