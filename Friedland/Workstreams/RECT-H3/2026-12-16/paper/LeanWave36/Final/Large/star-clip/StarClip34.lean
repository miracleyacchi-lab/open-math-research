import SharpMixed33
import CrossProfile29

/-! Stop the strictly falling star-charge sequence at the first
    cardinality K that saturates the *actual* radial-tangent span. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
section
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {r w k : ℕ}

theorem clip34 (A : Finset (Fin r) → Submodule 𝕜 V)
    (T : Fin r → Submodule 𝕜 V)
    (hi : ∀ I i, A (insert i I) = A I ⊔ T i)
    (hu : ∀ I i j, i ∉ I → j ∉ I →
      finrank 𝕜 (A (insert i I)) = finrank 𝕜 (A (insert j I)))
    (hc : ∀ I, A I ≠ ⊤ → ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      A I < A (insert i I) ⊓ A (insert j I))
    (I : Finset (Fin r)) (hk : k ≤ w)
    (hs : ∀ J : Finset (Fin r), J.card = I.card+k → A J = ⊤)
    (hw : ∀ i, i ∉ I → finrank 𝕜 (A (insert i I)) ≤ finrank 𝕜 (A I) + w) :
    2*finrank 𝕜 V+k*k ≤ 2*finrank 𝕜 (A I)+2*k*w+k := by
  induction k generalizing w I with
  | zero => rw [hs I (by simp),finrank_top];simp
  | succ k ih =>
    by_cases ht : A I = ⊤
    · rw [ht,finrank_top]
      have h := Nat.mul_le_mul_left (k+1) hk
      rw [Nat.mul_assoc]
      omega
    obtain _|w := w
    · omega
    obtain ⟨i,j,h₁,h₂,h₃,hh⟩ := hc I ht
    have h₄ : j ∉ insert i I := by simp [h₂,h₃]
    have h₅ := hw i h₁
    have h₆ := hw j h₂
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (A (insert i I)) (A (insert j I))
    have he : A (insert i I) ⊔ A (insert j I) = A (insert j (insert i I)) := by
      rw [hi,hi,hi,hi]
      simp only [sup_left_comm,sup_comm,sup_left_idem]
    rw [he] at hm
    have hlt := Submodule.finrank_lt_finrank_of_lt hh
    have hn (l) (hl : l ∉ insert i I) :
        finrank 𝕜 (A (insert l (insert i I))) ≤ finrank 𝕜 (A (insert i I)) + w := by
      rw [hu _ _ j hl h₄]
      omega
    have h := ih (insert i I) (by omega : k ≤ w) (fun J hJ => hs J (by
      rw [Finset.card_insert_of_notMem h₁] at hJ;omega)) hn
    rw [show (k+1)*(k+1) = k*k+2*k+1 by ring,
      show 2*(k+1)*(w+1) = 2*k*w+2*w+2*k+2 by ring]
    omega

end
variable {r a b c K H M : ℕ}

theorem incident_all34 (z : TripleMarks28 r a b c → ℂ)
    (x₀ : Fin a) (y₀ : Fin b)
    (h : ∀ U : Submodule ℂ (Pair31 a b), (∀ i j, crossed31 z i j ∈ U) → U = ⊤)
    (i : Fin r) :
    incident31 z {i} = LinearMap.range (pairMap28 (z ∘ Sum.inl) i) := by
  apply le_antisymm (incident_tangent31 z i)
  let T := pairMap28 (z ∘ Sum.inl) i
  let A : Pair31 a b →ₗ[ℂ] Pair31 a b := T.comp ((LinearMap.proj y₀).prod 0)
  let B : Pair31 a b →ₗ[ℂ] Pair31 a b :=
    T.comp ((0 : Pair31 a b →ₗ[ℂ] (Fin a → ℂ)).prod
      (LinearMap.pi fun j => (LinearMap.proj x₀ : (Fin a → ℂ) →ₗ[ℂ] ℂ).comp (LinearMap.proj j : Pair31 a b →ₗ[ℂ] (Fin a → ℂ))))
  let U := incident31 z {i}
  have hm := (incident_le31 z {i} U).mp le_rfl
  have hA : U.comap A = ⊤ := by
    apply h
    intro j k
    apply Submodule.mem_comap.mpr
    have he : A (crossed31 z j k) = yMark28 z k y₀ • crossed31 z j i := by
      funext y x
      simp [A,T,pairMap28,crossed31,yMark28,xMark28]
      ring
    rw [he]
    exact U.smul_mem _ (hm j i (Or.inr (Finset.mem_singleton_self i)))
  have hB : U.comap B = ⊤ := by
    apply h
    intro j k
    apply Submodule.mem_comap.mpr
    have he : B (crossed31 z j k) = xMark28 z j x₀ • crossed31 z i k := by
      funext y x
      simp [B,T,pairMap28,crossed31,yMark28,xMark28]
      ring
    rw [he]
    exact U.smul_mem _ (hm i k (Or.inl (Finset.mem_singleton_self i)))
  rintro _ ⟨⟨x,y⟩,rfl⟩
  have hx : T (x,0) ∈ U := Submodule.mem_comap.mp
    (show (fun _ : Fin b => x) ∈ U.comap A by rw [hA];exact Submodule.mem_top)
  have hy : T (0,y) ∈ U := Submodule.mem_comap.mp
    (show (fun j : Fin b => fun _ : Fin a => y j) ∈ U.comap B by rw [hB];exact Submodule.mem_top)
  have hs := U.add_mem hx hy
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add] at hs
  exact hs

def enumerate34 (I : Finset (Fin r)) : Fin I.card ↪ Fin r :=
  I.equivFin.symm.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : I ↪ Fin r)

theorem enumerate_mem34 (I : Finset (Fin r)) (j : Fin I.card) : enumerate34 I j ∈ I :=
  (I.equivFin.symm j).property

theorem saturate34 (u : KernelWord31 (expected a b c) a b c)
    (z : TripleMarks28 (expected a b c) a b c → ℂ)
    (hI : ∀ i, incident31 z {i} = LinearMap.range (pairMap28 (z ∘ Sum.inl) i))
    (I : Finset (Fin (expected a b c)))
    (he : deficit a b c ≤ I.card*(L a b+1-I.card))
    (hX : expected a b c + min (deficit a b c) (I.card*(L a b+1-I.card)) ≤
      finrank ℂ (crossSpace29 (z ∘ Sum.inl) (enumerate34 I))) :
    stars31 u z I = ⊤ := by
  have hsub : crossSpace29 (z ∘ Sum.inl) (enumerate34 I) ≤ stars31 u z I := by
    apply sup_le (le_trans (show radialSpan28 z ≤ wordSpace31 u z from le_sup_left) le_sup_left)
    apply iSup_le
    intro j
    apply le_trans _ le_sup_right
    rw [← hI]
    apply (incident_le31 _ _ _).mpr
    intro x y h
    apply (incident_le31 z I _).mp le_rfl
    simp only [Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Or.inl (enumerate_mem34 _ _)
    · exact Or.inr (enumerate_mem34 _ _)
  have h := hX.trans (Submodule.finrank_mono hsub)
  rw [min_eq_left he] at h
  have hall : stars31 u z I = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have hle : a*b ≤ expected a b c + deficit a b c := by unfold deficit;omega
    apply le_trans _ (hle.trans h)
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  exact hall

theorem actual_clip34 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (hK : K ≤ a) (he : deficit a b c ≤ K*(L a b+1-K))
    (hw : K ≤ L a b-M) :
    2*(deficit a b c-H) + K*K ≤ 2*K*(L a b-M)+K := by
  let r := expected a b c
  let w := L a b-M
  obtain ⟨u,hu,_,_,hg⟩ := hv
  have ha := hs.first
  have hb := hs.ordered₁
  have hr := (hs.ordered₂.trans (strict_labels28 hs)).le
  have ht := (expected_pos_lt_product hs).2.le
  have hq : Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ I : Finset (Fin r), I.card = K →
      r + min (deficit a b c) (I.card*(L a b+1-I.card)) ≤
      finrank ℂ (crossSpace29 (z ∘ Sum.inl) (enumerate34 I))) := by
    apply Contact.generic_forall
    intro I
    by_cases h : I.card = K
    · have hp : I.card ≤ a := h.le.trans hK
      have hb' := hp.trans hb
      let q := min (r-I.card) ((a-I.card)*(b-I.card))
      have hx := cross_rank29 (q:=q) (enumerate34 I) hp hb' (min_le_left _ _) (min_le_right _ _)
      apply (lift_open28 (c:=c) hx).mono
      intro z hz _
      unfold q at hz
      rw [cross_count29 hp hb' (hb'.trans hr) ht (by omega)] at hz
      exact hz
    · exact hg.mono fun _ _ hi => (h hi).elim
  obtain ⟨z,⟨⟨hz,hU⟩,hF⟩,hQ⟩ :=
    (((hg.and (star_uniform31 u hu)).and (crosses_full31 (hb.trans hr) hr)).and hq).nonempty
  have hI := incident_all34 z ⟨0,by omega⟩ ⟨0,by omega⟩ hF
  have htop (J : Finset (Fin r)) (hj : J.card = (∅ : Finset (Fin r)).card+K) :
      stars31 u z J = ⊤ := by
    simp only [Finset.card_empty,Nat.zero_add] at hj
    exact saturate34 u z hI J (by rwa [hj]) (hQ J hj)
  have hi (i) (_ : i ∉ (∅ : Finset (Fin r))) : finrank ℂ (stars31 u z (insert i ∅)) ≤
      finrank ℂ (stars31 u z ∅) + w := by
    rw [stars_insert31,stars_empty31,← quotient_sum31,hI,hz.2.2 i]
    exact le_of_eq (Nat.add_comm _ _)
  have h := clip34 (stars31 u z) (fun i => incident31 z {i}) (stars_insert31 u z) hU
    (stars_cross31 u z hF) ∅ hw htop hi
  rw [stars_empty31,hz.1] at h
  have hd : finrank ℂ (Pair31 a b) = a*b := by
    unfold Pair31
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  rw [hd] at h
  unfold deficit
  have hk := Nat.mul_le_mul_left K hw
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc 2 K] at h
  omega

#print axioms clip34
#print axioms incident_all34
#print axioms saturate34
#print axioms actual_clip34
end
end RectangularH3.FortyEight
