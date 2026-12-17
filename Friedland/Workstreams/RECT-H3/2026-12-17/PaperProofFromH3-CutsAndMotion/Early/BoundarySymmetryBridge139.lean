import BoundaryRadoBridge139
import OddBoundarySymmetricHall137
import Mathlib.Data.Fintype.Fin

/-! From BOUNDARY's permutation symmetry of the *actual* projected
subspaces, turn the one full quotient rank and symmetry into all Hall
inequalities. No additional numerical subset rank conditions appear. -/
namespace RectangularH3.OddBoundary139

open Module Submodule
open scoped BigOperators

private theorem joint_submodular {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq I]
    (U : I→Submodule K V) (T Q : Finset I) :
    finrank K (joint U (T∪Q)) + finrank K (joint U (T∩Q)) ≤
      finrank K (joint U T) + finrank K (joint U Q) := by
  have h₀ : joint U (T∩Q) ≤ joint U T ⊓ joint U Q := le_inf
    (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
  have h₁ := Submodule.finrank_mono h₀
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (joint U T) (joint U Q)
  rw [show joint U (T∪Q)=joint U T⊔joint U Q from Finset.sup_union]
  omega

private def pref (n j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val<j)

private theorem pref_card {n j : ℕ} (hj : j≤n) : (pref n j).card=j := by
  simpa [pref,Nat.min_eq_right hj] using (Fin.card_filter_val_lt (n:=n) (m:=j))

/-- Symmetry under label permutations plus full total dimension implies
all rank inequalities for the projected family. -/
theorem hall_of_symmetric_joints {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (U : Fin n→Submodule K V)
    (sym : ∀ T Q : Finset (Fin n), T.card=Q.card → finrank K (joint U T)=finrank K (joint U Q))
    (total : finrank K (joint U Finset.univ)=n) :
    ∀ T : Finset (Fin n), T.card ≤ finrank K (joint U T) := by
  let d j := finrank K (joint U (pref n j))
  have eqd (T : Finset (Fin n)) : finrank K (joint U T)=d T.card := by
    apply sym
    exact (pref_card (by simpa using Finset.card_le_univ T)).symm
  have hm : ∀ j, j<n → d j≤d (j+1) := by
    intro j _
    apply Submodule.finrank_mono
    apply Finset.sup_mono
    intro i hi
    simp only [pref,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  have hc : ∀ j, j+1<n → d (j+2)+d j≤2*d (j+1) := by
    intro j hj
    let X := pref n j
    let i₀ : Fin n := ⟨j,by omega⟩
    let i₁ : Fin n := ⟨j+1,hj⟩
    have hn₀ : i₀∉X := by simp [X,pref,i₀]
    have hn₁ : i₁∉X := by simp [X,pref,i₁]
    have hne : i₀ ≠ i₁ := by
      intro hh
      have h := congrArg Fin.val hh
      dsimp [i₀,i₁] at h
      omega
    let A := insert i₀ X
    let B := insert i₁ X
    have hX : X.card=j := pref_card (by omega)
    have hA : A.card=j+1 := by simp [A,hn₀,hX]
    have hB : B.card=j+1 := by simp [B,hn₁,hX]
    have hI : A∩B=X := by
      ext i
      simp only [A,B,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hi|hi,hj|hj⟩
        · exact (hne (hi.symm.trans hj)).elim
        · exact hj
        · exact hi
        · exact hi
      · intro hi
        exact ⟨Or.inr hi,Or.inr hi⟩
    have hU : (A∪B).card=j+2 := by
      have h := Finset.card_union_add_card_inter A B
      rw [hA,hB,hI,hX] at h
      omega
    have h := joint_submodular U A B
    rw [eqd (A∪B),eqd (A∩B),eqd A,eqd B,hI,hX,hA,hB,hU] at h
    omega
  have ht : d n=n := by
    have h : pref n n=Finset.univ := by
      ext i
      simp [pref]
    change finrank K (joint U (pref n n))=n
    rw [h]
    exact total
  intro T
  rw [eqd T]
  exact RectangularH3.OddBoundary137.card_rank_hall hm hc ht T.card
    (by simpa using Finset.card_le_univ T)

/-- Final diagonal quotient selection, assuming the two remaining
geometric facts: full total dimension and symmetry for the projections
of the attainable sets in the *same* 3D-evaluation quotient. -/
theorem last_evaluation_from_symmetry {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (e : W →ₗ[ℂ] V) (he : Function.Injective e) (A : Fin n→Set V)
    (sym : ∀ T Q : Finset (Fin n), T.card=Q.card →
      finrank ℂ (joint (fun i => span ℂ (e.range.mkQ '' A i)) T) =
      finrank ℂ (joint (fun i => span ℂ (e.range.mkQ '' A i)) Q))
    (total : finrank ℂ (joint (fun i => span ℂ (e.range.mkQ '' A i)) Finset.univ)=n) :
    ∃ r : Fin n→V, (∀ i, r i∈A i) ∧ ∀ (w : W) (f : Fin n→ℂ),
      e w + ∑ i, f i • r i=0 → w=0 ∧ ∀ i, f i=0 :=
  last_evaluation_from_hall e he A (hall_of_symmetric_joints _ sym total)

#print axioms hall_of_symmetric_joints
#print axioms last_evaluation_from_symmetry
end RectangularH3.OddBoundary139
