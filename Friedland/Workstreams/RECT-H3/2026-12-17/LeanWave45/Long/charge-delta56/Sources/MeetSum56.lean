import Descending56

/-! Reverse the flag until the common tangent intersection stabilizes.
No assumption that the common space is zero is used here. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r n c M w : ℕ}

theorem meet_layers56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V)
    (hY : ∀ i, Y i ∈ S) (hgen : Erasures56 S Y c) (hr : c<r)
    (hu : MeetSym56 S T) (hm : ∀ i, finrank ℂ (T i ⊓ S : Submodule ℂ V)=M)
    (n : ℕ) (I : Finset (Fin r)) (i : Fin r) (hi : i ∉ I)
    (hn : finrank ℂ (meet56 S T (insert i I)) < n)
    (hc : (insert i I : Finset (Fin r)).card + finrank ℂ (meet56 S T (insert i I)) ≤ c) :
    finrank ℂ (layer34 S T Y (meet56 S T I)) +
      (finrank ℂ S-M)*finrank ℂ (meet56 S T Finset.univ) ≤
    finrank ℂ (layer34 S T Y (meet56 S T Finset.univ)) +
      (finrank ℂ S-M)*finrank ℂ (meet56 S T (insert i I)) := by
  induction n generalizing I i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,hj⟩ : ∃ j, j ∉ insert i I := by
      by_contra! h
      rw [Finset.eq_univ_of_forall h,Finset.card_univ,Fintype.card_fin] at hc
      omega
    have hx := meet_step56 S T Y hY hgen hu hm I i j hi hj (by omega)
    by_cases h : finrank ℂ (meet56 S T (insert i I)) ≤
        finrank ℂ (meet56 S T (insert j (insert i I)))
    · have hp := meet_stationary56 S T hu _ j hj h
      rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero,Nat.add_zero,hp] at hx
      rw [hp]
      exact Nat.add_le_add_right hx _
    have ht := ih (insert i I) j hj (by omega)
      (by rw [Finset.card_insert_of_notMem hj];omega)
    have hδ := congrArg (fun x => (finrank ℂ S-M)*x) (Nat.sub_add_cancel (le_of_not_ge h))
    rw [Nat.mul_add] at hδ
    omega

theorem meet_price56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V)
    (hY : ∀ i, Y i ∈ S) (hgen : Erasures56 S Y c) (hr : c<r)
    (hu : MeetSym56 S T) (hm : ∀ i, finrank ℂ (T i ⊓ S : Submodule ℂ V)=M)
    (hw : ∀ i, finrank ℂ ((T i).map S.mkQ)=w) (hc : w<c) :
    finrank ℂ (layer34 S T Y ⊤) + M*(w-finrank ℂ (meet56 S T Finset.univ)) ≤
      r*M+finrank ℂ S*w := by
  let U := meet56 S T Finset.univ
  let i : Fin r := ⟨0,by omega⟩
  have hsingle : finrank ℂ (meet56 S T (insert i ∅)) = w := by
    rw [meet_insert56,meet_empty56,top_inf_eq,hw]
  have ht := meet_layers56 S T Y hY hgen hr hu hm (w+1) ∅ i (by simp)
    (by omega) (by simp only [hsingle,Finset.card_insert_of_notMem (Finset.notMem_empty i),
      Finset.card_empty];omega)
  rw [meet_empty56,hsingle] at ht
  have hb : finrank ℂ (layer34 S T Y ⊥) ≤ r*M := by
    apply (base_layer34 S T Y).trans
    simp [hm]
  have h₀ : finrank ℂ (layer34 S T Y U) ≤
      finrank ℂ (layer34 S T Y ⊥) + finrank ℂ S * finrank ℂ U := by
    obtain ⟨e,_,he⟩ := hgen ∅ (by simp)
    have hh := layer_gain34 S T Y e hY he ⊥ bot_le ⊥ U
      (fun _ _ => bot_le) (δ:=finrank ℂ U) (fun j => by
        have h₁ := quotient_cut31 ⊥ (U ⊓ (T (e j)).map S.mkQ)
        have h₂ := Submodule.finrank_mono
          (show (U ⊓ (T (e j)).map S.mkQ : Submodule ℂ (V ⧸ S)) ≤ U from inf_le_left)
        omega)
    rwa [finrank_bot,Nat.sub_zero] at hh
  have hm' : M≤finrank ℂ S :=
    (hm i).symm.le.trans (Submodule.finrank_mono inf_le_right)
  have hw' : finrank ℂ U≤w := by
    rw [← hw i]
    apply Submodule.finrank_mono
    intro x hx
    simp only [U,meet56,Submodule.mem_iInf] at hx
    exact hx i (Finset.mem_univ i)
  have h₁ := congrArg (fun x => x*w) (Nat.sub_add_cancel hm')
  have h₂ := congrArg (fun x => x*finrank ℂ U) (Nat.sub_add_cancel hm')
  have h₃ := congrArg (fun x => M*x) (Nat.sub_add_cancel hw')
  rw [Nat.add_mul] at h₁ h₂
  rw [Nat.mul_add] at h₃
  unfold U at *
  omega

#print axioms meet_layers56
#print axioms meet_price56
end
end RectangularH3.FortyEight
