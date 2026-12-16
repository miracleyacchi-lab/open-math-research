import MarkAvoid35
import StarClip34
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A strict double drop for costs at least two. The low-rank forms used
    here are chosen after all the marks; the avoidance theorem is
    uniform and no extra incidence hypothesis is needed. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem separating35 {A : Submodule ℂ V} {x : V} (hx : x ∉ A) :
    ∃ F : V →ₗ[ℂ] ℂ, F x ≠ 0 ∧ A ≤ LinearMap.ker F := by
  obtain ⟨F,hF,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨F,hF,?_⟩
  intro v hv
  apply LinearMap.mem_ker.mpr
  have hm : F v ∈ A.map F := ⟨v,hv,rfl⟩
  rwa [h,Submodule.mem_bot] at hm

private theorem split_two35 {A B : Submodule ℂ V} (h : finrank ℂ A + 2 ≤ finrank ℂ B) (x : V) :
    ∃ G : V →ₗ[ℂ] ℂ, G x = 0 ∧ A ≤ LinearMap.ker G ∧ ¬ B ≤ LinearMap.ker G := by
  let P := Submodule.span ℂ ({x} : Set V)
  classical
  have hs : finrank ℂ P ≤ 1 := by simpa [P] using (finrank_span_le_card (R:=ℂ) ({x} : Set V))
  have hm := Submodule.finrank_sup_add_finrank_inf_eq A P
  have hn : ¬ B ≤ A ⊔ P := fun he => by have := Submodule.finrank_mono he;omega
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ (B : Set V) ⊆ (A ⊔ P : Submodule ℂ V) from hn)
  obtain ⟨G,hne,hG⟩ := separating35 hv'
  exact ⟨G,LinearMap.mem_ker.mp (hG (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))),
    le_trans le_sup_left hG,fun he => hne (LinearMap.mem_ker.mp (he hv))⟩

private theorem two_gain35 {A B : Submodule ℂ V} (h : A ≤ B)
    (F G : V →ₗ[ℂ] ℂ) (hf : A ≤ LinearMap.ker F) (hg : A ≤ LinearMap.ker G)
    (x y : V) (hx : x ∈ B) (hy : y ∈ B)
    (hne : F x*G y ≠ G x*F y) : finrank ℂ A + 2 ≤ finrank ℂ B := by
  let P := A ⊔ Submodule.span ℂ ({x} : Set V)
  have hp : P ≤ B := sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have hl : A < P := by
    apply lt_of_le_not_ge le_sup_left
    intro hh
    have hx' : x ∈ A := hh (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    exact hne (by rw [LinearMap.mem_ker.mp (hf hx'),LinearMap.mem_ker.mp (hg hx'),zero_mul,zero_mul])
  let D := F x • G-G x • F
  have hD : P ≤ LinearMap.ker D := by
    apply sup_le
    · intro v hv
      apply LinearMap.mem_ker.mpr
      change F x*G v-G x*F v = 0
      rw [LinearMap.mem_ker.mp (hf hv),LinearMap.mem_ker.mp (hg hv),mul_zero,mul_zero,sub_self]
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      change F x*G x-G x*F x = 0
      exact sub_eq_zero.mpr (mul_comm _ _)
  have hu : P < B := lt_of_le_not_ge hp (fun hb =>
    hne (sub_eq_zero.mp (LinearMap.mem_ker.mp (hD (hb hy)))))
  exact Nat.le_trans (Nat.succ_le_succ (Submodule.finrank_lt_finrank_of_lt hl))
    (Submodule.finrank_lt_finrank_of_lt hu)
end

def row35 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    (Fin a → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun x := fun j k => yMark28 z i j * x k
  map_add' := by intros;funext j k;simp [mul_add]
  map_smul' := by intros;funext j k;simp [mul_left_comm]

def col35 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    (Fin b → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun y := fun j k => y j * xMark28 z i k
  map_add' := by intros;funext j k;simp [add_mul]
  map_smul' := by intros;funext j k;simp [mul_assoc]

theorem two_polar35 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (full : ∀ S : Submodule ℂ (Pair31 a b), (∀ i j, crossed31 z i j ∈ S) → S = ⊤)
    (ha : Avoid35 (z ∘ Sum.inl))
    (I : Finset (Fin r)) (hp : stars31 u z I ≠ ⊤)
    (hcost : ∀ i, i ∉ I → finrank ℂ (stars31 u z I)+2 ≤ finrank ℂ (stars31 u z (insert i I))) :
    ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      finrank ℂ (stars31 u z I) + 2 ≤ finrank ℂ
        (stars31 u z (insert i I) ⊓ stars31 u z (insert j I) : Submodule ℂ (Pair31 a b)) := by
  let A := stars31 u z I
  let X := crossed31 z
  have hn : ¬ ∀ k l, X k l ∈ A := fun h => hp (full _ h)
  obtain ⟨k,hk⟩ := not_forall.mp hn
  obtain ⟨l,hl⟩ := not_forall.mp hk
  obtain ⟨F,hF,hFA⟩ := separating35 hl
  have hm (J : Finset (Fin r)) (i j) (hx : i ∈ J ∨ j ∈ J) : X i j ∈ stars31 u z J :=
    (incident_le31 z J _).mp le_sup_right i j hx
  have hex : ∃ i, F (X i l) ≠ 0 ∧ F (X k i) ≠ 0 := by
    by_contra! h
    have ht := ha (F.comp (row35 z l)) 0 (F.comp (col35 z k)) 0 (fun i => by
      change F (X i l)*F (X k i) = 0*0
      by_cases hi : F (X i l) = 0
      · rw [hi,zero_mul,zero_mul]
      · rw [h i hi,mul_zero,zero_mul]) (xMark28 z k) (yMark28 z l)
    change F (X k l)*F (X k l) = 0*0 at ht
    exact mul_ne_zero hF hF (by simpa using ht)
  obtain ⟨i,hi,hk'⟩ := hex
  have hi' : i ∉ I := fun h => hi (LinearMap.mem_ker.mp (hFA (hm I i l (.inl h))))
  obtain ⟨G,hG,hGA,hout⟩ := split_two35 (hcost i hi') (X k i)
  have hdet : ∃ j, F (X j i)*G (X i j) ≠ G (X j i)*F (X i j) := by
    by_contra! h
    have he := ha (F.comp (row35 z i)) (G.comp (row35 z i)) (G.comp (col35 z i))
      (F.comp (col35 z i)) h
    have h' (s t) : F (X s i)*G (X i t) = G (X s i)*F (X i t) :=
      he (xMark28 z s) (yMark28 z t)
    have hrow (t) : G (X i t) = 0 := by
      have hv := h' k t
      rw [hG,zero_mul] at hv
      exact (mul_eq_zero.mp hv).resolve_left hk'
    have hcol (s) : G (X s i) = 0 := by
      have hv := h' s l
      rw [hrow,mul_zero] at hv
      exact (mul_eq_zero.mp hv.symm).resolve_right hi
    apply hout
    rw [stars_insert31]
    apply sup_le hGA
    apply (incident_le31 _ _ _).mpr
    intro s t ht
    simp only [Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact LinearMap.mem_ker.mpr (hrow t)
    · exact LinearMap.mem_ker.mpr (hcol s)
  obtain ⟨j,hj⟩ := hdet
  refine ⟨i,j,hi',?_,?_,?_⟩
  · intro hj'
    have h := hm I j i (Or.inl hj')
    exact hj (by rw [LinearMap.mem_ker.mp (hFA h),LinearMap.mem_ker.mp (hGA h),zero_mul,zero_mul])
  · rintro rfl
    exact hj (mul_comm _ _)
  · apply two_gain35 _ F G hFA hGA (X j i) (X i j) _ _ hj
    · rw [stars_insert31,stars_insert31]
      exact le_inf le_sup_left le_sup_left
    · exact ⟨hm _ _ _ (.inr (Finset.mem_insert_self _ _)),hm _ _ _ (.inl (Finset.mem_insert_self _ _))⟩
    · exact ⟨hm _ _ _ (.inl (Finset.mem_insert_self _ _)),hm _ _ _ (.inr (Finset.mem_insert_self _ _))⟩

#print axioms two_polar35
end
end RectangularH3.FortyEight

/-! A cost at least two loses two units at every nonterminal step.
    Consequently the missing quotient dimension is bounded by
    s(w+1−s) for some s≤K with 2s≤w+1. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
section
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {r w k : ℕ}

theorem double_clip35 (A : Finset (Fin r) → Submodule 𝕜 V)
    (T : Fin r → Submodule 𝕜 V)
    (hi : ∀ I i, A (insert i I) = A I ⊔ T i)
    (hu : ∀ I i j, i ∉ I → j ∉ I →
      finrank 𝕜 (A (insert i I)) = finrank 𝕜 (A (insert j I)))
    (hc : ∀ I, A I ≠ ⊤ → ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      A I < A (insert i I) ⊓ A (insert j I))
    (hd : ∀ I, A I ≠ ⊤ → (∀ i, i ∉ I → finrank 𝕜 (A I)+2 ≤ finrank 𝕜 (A (insert i I))) →
      ∃ i j, i ∉ I ∧ j ∉ I ∧ j ≠ i ∧
      finrank 𝕜 (A I)+2 ≤ finrank 𝕜 (A (insert i I) ⊓ A (insert j I) : Submodule 𝕜 V))
    (I : Finset (Fin r))
    (hs : ∀ J : Finset (Fin r), J.card = I.card+k → A J = ⊤)
    (hw : ∀ i, i ∉ I → finrank 𝕜 (A (insert i I)) ≤ finrank 𝕜 (A I) + w) :
    ∃ s, s≤k ∧ 2*s≤w+1 ∧ finrank 𝕜 V ≤ finrank 𝕜 (A I)+s*(w+1-s) := by
  induction k generalizing w I with
  | zero => exact ⟨0,le_rfl,by omega,by rw [hs I (by simp),finrank_top];omega⟩
  | succ k ih =>
    by_cases ht : A I = ⊤
    · exact ⟨0,by omega,by omega,by rw [ht,finrank_top];omega⟩
    by_cases hp : ∀ i, i ∉ I → finrank 𝕜 (A I)+2 ≤ finrank 𝕜 (A (insert i I))
    · obtain ⟨i,j,h₁,h₂,h₃,hh⟩ := hd I ht hp
      have h₄ : j ∉ insert i I := by simp [h₂,h₃]
      have h₅ := hw i h₁
      have h₆ := hw j h₂
      have h₇ := hp i h₁
      have hm := Submodule.finrank_sup_add_finrank_inf_eq (A (insert i I)) (A (insert j I))
      have he : A (insert i I) ⊔ A (insert j I) = A (insert j (insert i I)) := by
        rw [hi,hi,hi,hi]
        simp only [sup_left_comm,sup_comm,sup_left_idem]
      rw [he] at hm
      have hn (l) (hl : l ∉ insert i I) :
          finrank 𝕜 (A (insert l (insert i I))) ≤ finrank 𝕜 (A (insert i I)) + (w-2) := by
        rw [hu _ _ j hl h₄]
        omega
      obtain ⟨s,hk,htwo,h⟩ := ih (insert i I) (fun J hJ => hs J (by
        rw [Finset.card_insert_of_notMem h₁] at hJ;omega)) hn
      have hc' : (s+1)*(w+1-(s+1))=s*(w-2+1-s)+w := by
        let d := w-2+1-s
        have hw' : w=s+d+1 := by unfold d;omega
        rw [show w+1-(s+1)=d+1 by unfold d;omega]
        change (s+1)*(d+1)=s*d+w
        rw [hw']
        ring
      exact ⟨s+1,by omega,by omega,by rw [hc'];omega⟩
    · push Not at hp
      obtain ⟨i,hi',hi''⟩ := hp
      have hw' (l) (hl : l ∉ I) : finrank 𝕜 (A (insert l I)) ≤ finrank 𝕜 (A I)+1 := by
        rw [hu _ _ i hl hi']
        omega
      have h := star_charge31 A T hi hu hc I hw'
      obtain ⟨j,_,hj,_,_,hh⟩ := hc I ht
      have h₁ := Submodule.finrank_lt_finrank_of_lt (hh.trans_le inf_le_left)
      have h₂ := hw j hj
      exact ⟨1,by omega,by omega,by simp only [Nat.one_mul];omega⟩

end
variable {a b c H M K : ℕ}

theorem actual_double35 (hs : Strict a b c) (hv : GenuineMax33 a b c H M)
    (hK : K ≤ a) (he : deficit a b c ≤ K*(L a b+1-K))
    (hroom : 2*(a+b) < expected a b c) :
    ∃ s, s≤K ∧ 2*s≤L a b-M+1 ∧ deficit a b c-H ≤ s*(L a b-M+1-s) := by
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
  have havoid := lift_open28 (c:=c) (avoid35 (K:=ℂ) hroom)
  obtain ⟨z,⟨⟨⟨hz,hU⟩,hF⟩,hQ⟩,hA⟩ :=
    ((((hg.and (star_uniform31 u hu)).and (crosses_full31 (hb.trans hr) hr)).and hq).and havoid).nonempty
  have hI := incident_all34 z ⟨0,by omega⟩ ⟨0,by omega⟩ hF
  have htop (J : Finset (Fin r)) (hj : J.card = (∅ : Finset (Fin r)).card+K) :
      stars31 u z J = ⊤ := by
    simp only [Finset.card_empty,Nat.zero_add] at hj
    exact saturate34 u z hI J (by rwa [hj]) (hQ J hj)
  have hi (i) (_ : i ∉ (∅ : Finset (Fin r))) : finrank ℂ (stars31 u z (insert i ∅)) ≤
      finrank ℂ (stars31 u z ∅) + w := by
    rw [stars_insert31,stars_empty31,← quotient_sum31,hI,hz.2.2 i]
    exact le_of_eq (Nat.add_comm _ _)
  obtain ⟨s,hk,htwo,h⟩ := double_clip35 (k:=K) (stars31 u z)
    (fun i => incident31 z {i}) (stars_insert31 u z) hU (stars_cross31 u z hF)
    (two_polar35 u z hF hA) ∅ htop hi
  rw [stars_empty31,hz.1] at h
  have hd : finrank ℂ (Pair31 a b) = a*b := by
    unfold Pair31
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  rw [hd] at h
  refine ⟨s,hk,htwo,?_⟩
  unfold deficit
  change a*b ≤ expected a b c+H+s*(L a b-M+1-s) at h
  omega

#print axioms double_clip35
#print axioms actual_double35
end
end RectangularH3.FortyEight
