import FlagJets34

/-! A telescoping bound for the space of motions respecting all local
    tangent intersections. Distinct subsets are compared by dimension,
    never by a pointwise direct-sum assumption. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r m : ℕ}

theorem rank_drop34 (A B J : Submodule ℂ V) (h : A ≤ B)
    (he : finrank ℂ (A ⊔ J : Submodule ℂ V) = finrank ℂ B) :
    finrank ℂ ((B ⊓ J : Submodule ℂ V).map A.mkQ) +
        (finrank ℂ (B ⊔ J : Submodule ℂ V) - finrank ℂ B) = finrank ℂ B - finrank ℂ A := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq A J
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq B J
  have h₃ := quotient_cut31 A (B ⊓ J)
  rw [inf_right_comm,inf_of_le_right h] at h₃
  have h₄ := Submodule.finrank_mono (show B ≤ B ⊔ J from le_sup_left)
  omega

def ThickFlag34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (U : Finset (Fin r) → Submodule ℂ (V ⧸ S)) (m : ℕ) : Prop :=
  ∀ I, U I ≠ ⊤ → ∃ P : Submodule ℂ V, P ≤ S ∧ I.card*m ≤ finrank ℂ P ∧
    ∀ D, respects34 S T D → P ≤ (U I).comap D

def Omitted34 (S : Submodule ℂ V) (Y : Fin r → V) : Prop :=
  ∀ i, ∃ e : Fin (r-1) → Fin r, (∀ j, e j ≠ i) ∧ Submodule.span ℂ (Set.range (Y ∘ e)) = S

private theorem extend_flag34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (Y : Fin r → V) (hY : ∀ i, Y i ∈ S) (ho : Omitted34 S Y)
    (U : Finset (Fin r) → Submodule ℂ (V ⧸ S))
    (hi : ∀ I i, U (insert i I) = U I ⊔ (T i).map S.mkQ)
    (hu : ∀ I i j, i ∉ I → j ∉ I →
      finrank ℂ (U (insert i I)) = finrank ℂ (U (insert j I)))
    (ht : ThickFlag34 S T U m)
    (I : Finset (Fin r)) (i : Fin r) (hx : i ∉ I) (ha : U I ≠ ⊤)
    (δ : ℕ)
    (hh : ∀ j, j ∉ insert i I →
      finrank ℂ (U (insert j (insert i I))) = finrank ℂ (U (insert i I)) + δ) :
    finrank ℂ (layer34 S T Y (U (insert i I))) ≤ finrank ℂ (layer34 S T Y (U I)) +
      (finrank ℂ S-I.card*m)*(finrank ℂ (U (insert i I))-finrank ℂ (U I)-δ) := by
  obtain ⟨P,hp,hp',hD⟩ := ht I ha
  obtain ⟨e,he,hgen⟩ := ho i
  refine (layer_gain34 S T Y e hY hgen P hp (U I) (U (insert i I)) hD
    (δ := finrank ℂ (U (insert i I))-finrank ℂ (U I)-δ) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hp' _)) _)
  intro j
  by_cases hmem : e j ∈ I
  · have hl : (T (e j)).map S.mkQ ≤ U I := by
      have h := hi I (e j)
      rw [Finset.insert_eq_of_mem hmem] at h
      exact sup_eq_left.mp h.symm
    have hz : (U (insert i I) ⊓ (T (e j)).map S.mkQ :
        Submodule ℂ (V ⧸ S)).map (U I).mkQ = ⊥ := by
      apply bot_unique
      rintro _ ⟨x,hx',rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hl hx'.2)
    rw [hz,finrank_bot]
    exact Nat.zero_le _
  have hj : e j ∉ insert i I := by simp [he j,hmem]
  have hle : U I ≤ U (insert i I) := by rw [hi]; exact le_sup_left
  have he' := hu I (e j) i hmem hx
  rw [hi I (e j)] at he'
  have h := rank_drop34 _ _ _ hle he'
  have he'' := hh (e j) hj
  rw [hi (insert i I) (e j)] at he''
  omega

private theorem telescope_nat34 {f f' g H k m A B C D : ℕ}
    (h₁ : f' ≤ f + (H-k*m)*(B-A-(C-B)))
    (h₂ : g + m*(D-C) ≤ f' + (H-(k+1)*m)*(C-B))
    (hm : (k+1)*m ≤ H) (hd : C ≤ D) (hr : B ≤ C) (hδ : C-B ≤ B-A) :
    g + m*(D-B) ≤ f + (H-k*m)*(B-A) := by
  have he : D-B = (D-C)+(C-B) := by omega
  have hm' : (H-(k+1)*m)+m = H-k*m := by rw [Nat.add_mul] at hm ⊢;omega
  rw [he,Nat.mul_add,← Nat.add_assoc]
  apply (Nat.add_le_add_right h₂ _).trans
  rw [Nat.add_assoc,← Nat.add_mul,hm']
  apply (Nat.add_le_add_right h₁ _).trans
  rw [Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel hδ]

theorem telescope34 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V)
    (hY : ∀ i, Y i ∈ S) (ho : Omitted34 S Y)
    (U : Finset (Fin r) → Submodule ℂ (V ⧸ S))
    (hi : ∀ I i, U (insert i I) = U I ⊔ (T i).map S.mkQ)
    (hu : ∀ I i j, i ∉ I → j ∉ I →
      finrank ℂ (U (insert i I)) = finrank ℂ (U (insert j I)))
    (ht : ThickFlag34 S T U m) (hall : U Finset.univ = ⊤)
    (n : ℕ) (I : Finset (Fin r)) (i : Fin r)
    (hn : r ≤ I.card + n) (hx : i ∉ I) :
    finrank ℂ (layer34 S T Y ⊤) + m*(finrank ℂ (V ⧸ S)-finrank ℂ (U (insert i I))) ≤
    finrank ℂ (layer34 S T Y (U I)) +
      (finrank ℂ S-I.card*m)*(finrank ℂ (U (insert i I))-finrank ℂ (U I)) := by
  induction n generalizing I i with
  | zero =>
    have h := Finset.card_le_univ (insert i I)
    rw [Fintype.card_fin,Finset.card_insert_of_notMem hx] at h
    omega
  | succ n ih =>
    have hle : U I ≤ U (insert i I) := by rw [hi]; exact le_sup_left
    by_cases ha : U I = ⊤
    · have hb := top_unique (ha ▸ hle : ⊤ ≤ U (insert i I))
      rw [ha,hb,finrank_top]
      simp
    by_cases hb : U (insert i I) = ⊤
    · have h := extend_flag34 S T Y hY ho U hi hu ht I i hx ha 0
        (fun j _ => by rw [hi (insert i I) j,hb,top_sup_eq,Nat.add_zero])
      rw [hb,finrank_top] at h ⊢
      simpa using h
    obtain ⟨j,hj⟩ : ∃ j, j ∉ insert i I := by
      by_contra! h
      exact hb ((congrArg U (Finset.eq_univ_of_forall h)).trans hall)
    have hr : U (insert i I) ≤ U (insert j (insert i I)) := by
      rw [hi (insert i I) j]
      exact le_sup_left
    have hrr := Submodule.finrank_mono hr
    have he : j ∉ I := fun h => hj (Finset.mem_insert_of_mem h)
    have he' := hu I j i he hx
    rw [hi I j] at he'
    have hδ := rank_drop34 _ _ _ hle he'
    rw [← hi (insert i I) j] at hδ
    have h' := ih (insert i I) j (by rw [Finset.card_insert_of_notMem hx];omega) hj
    rw [Finset.card_insert_of_notMem hx] at h'
    obtain ⟨P,hP,hM,_⟩ := ht (insert i I) hb
    rw [Finset.card_insert_of_notMem hx] at hM
    have h := extend_flag34 S T Y hY ho U hi hu ht I i hx ha
      (finrank ℂ (U (insert j (insert i I))) - finrank ℂ (U (insert i I)))
      (fun l hl => (hu (insert i I) l j hl hj).trans (Nat.add_sub_of_le hrr).symm)
    exact telescope_nat34 h h' (hM.trans (Submodule.finrank_mono hP))
      (Submodule.finrank_le _) hrr (by omega)

#print axioms rank_drop34
#print axioms telescope34
end
end RectangularH3.FortyEight
