import FlagJets34

/-! A dual telescope with the actual common tangent space retained.
The first lemma strengthens layer_gain34 by keeping the intersection
with the old filter when passing to the kernel. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {r n δ c M : ℕ}

theorem filter_gain56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (Y : Fin r → V) (e : Fin n → Fin r)
    (hY : ∀ i, Y i ∈ S) (hgen : Submodule.span ℂ (Set.range (Y ∘ e)) = S)
    (P : Submodule ℂ V) (hp : P ≤ S) (A B : Submodule ℂ (V ⧸ S))
    (hD : ∀ D, respects34 S T D → P ≤ A.comap D)
    (hδ : ∀ j, finrank ℂ ((B ⊓ (T (e j)).map S.mkQ :
        Submodule ℂ (V ⧸ S)).map A.mkQ) ≤ δ) :
    finrank ℂ (layer34 S T Y B) ≤ finrank ℂ (layer34 S T Y (B ⊓ A)) +
      (finrank ℂ S - finrank ℂ P)*δ := by
  classical
  let q := P.mkQ ∘ Y ∘ e
  have hs : Submodule.span ℂ (Set.range q) = S.map P.mkQ := by
    rw [← hgen,Submodule.map_span,← Set.range_comp]
  obtain ⟨κ,t,ht,hb,hi⟩ := exists_linearIndependent' ℂ q
  let _ : Fintype κ := Fintype.ofInjective t ht
  rw [← hb] at hs
  have hk : Fintype.card κ = finrank ℂ S - finrank ℂ P := by
    have h := quotient_above28 S P hp
    rw [← hs,finrank_span_eq_card hi] at h
    omega
  let W := layer34 S T Y B
  let U := fun j => (B ⊓ (T (e (t j))).map S.mkQ : Submodule ℂ (V ⧸ S)).map A.mkQ
  let f : W →ₗ[ℂ] (∀ j, U j) := LinearMap.pi fun j =>
    ((A.mkQ.comp S.mkQ).comp ((LinearMap.proj (e (t j))).comp W.subtype)).codRestrict _
      (fun v => ⟨_,⟨v.property.2.1 _,⟨_,v.property.1 _,rfl⟩⟩,rfl⟩)
  have hR : finrank ℂ (LinearMap.range f) ≤ (finrank ℂ S - finrank ℂ P)*δ := by
    have h := (LinearMap.range f).finrank_le
    rw [finrank_pi_fintype] at h
    apply h.trans
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => hδ (t j))
    simp [hk]
  let K := LinearMap.ker f
  have h (v : K) : v.val.val ∈ layer34 S T Y (B ⊓ A) := by
    refine ⟨v.val.property.1,?_,v.val.property.2.2⟩
    obtain ⟨D,hd,he⟩ := v.val.property.2.2
    have hP : P ≤ LinearMap.ker (A.mkQ.comp D) := by
      intro x hx
      exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero A).mpr (hD D hd hx))
    let G := P.liftQ (A.mkQ.comp D) hP
    have hG : S.map P.mkQ ≤ LinearMap.ker G := by
      rw [← hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change A.mkQ (D (Y (e (t j)))) = 0
      rw [he]
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp v.property) j)
    intro i
    refine ⟨v.val.property.2.1 i,?_⟩
    apply (Submodule.Quotient.mk_eq_zero A).mp
    rw [← he]
    exact LinearMap.mem_ker.mp (hG ⟨_,hY i,rfl⟩)
  let g := (W.subtype.comp K.subtype).codRestrict _ h
  have hg : Function.Injective g := by
    intro u v huv
    have hh := congrArg Subtype.val huv
    exact Subtype.ext (Subtype.ext hh)
  have hK := LinearMap.finrank_le_finrank_of_injective hg
  exact f.finrank_range_add_finrank_ker.ge.trans
    ((Nat.add_le_add hR hK).trans_eq (Nat.add_comm _ _))

def meet56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (I : Finset (Fin r)) : Submodule ℂ (V ⧸ S) := ⨅ i ∈ I, (T i).map S.mkQ

omit [FiniteDimensional ℂ V] in
theorem meet_insert56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (I : Finset (Fin r)) (i : Fin r) :
    meet56 S T (insert i I) = meet56 S T I ⊓ (T i).map S.mkQ := by
  ext x
  simp only [meet56,Submodule.mem_iInf,Submodule.mem_inf,Finset.mem_insert]
  refine ⟨fun h => ⟨fun j hj => h _ (.inr hj),h _ (.inl rfl)⟩,?_⟩
  rintro ⟨h,h'⟩ j (rfl|hj)
  · exact h'
  · exact h j hj

omit [FiniteDimensional ℂ V] in
theorem meet_empty56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) :
    meet56 S T ∅ = ⊤ := by simp [meet56]

def MeetSym56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) : Prop :=
  ∀ (I : Finset (Fin r)) (i j : Fin r), i ∉ I → j ∉ I →
    finrank ℂ (meet56 S T (insert i I)) = finrank ℂ (meet56 S T (insert j I))

def Erasures56 (S : Submodule ℂ V) (Y : Fin r → V) (c : ℕ) : Prop :=
  ∀ I : Finset (Fin r), I.card ≤ c →
    ∃ e : Fin (r-c) → Fin r, (∀ j, e j ∉ I) ∧ Submodule.span ℂ (Set.range (Y ∘ e)) = S

theorem meet_stationary56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (hu : MeetSym56 S T) (I : Finset (Fin r)) (i : Fin r) (hi : i ∉ I)
    (h : finrank ℂ (meet56 S T I) ≤ finrank ℂ (meet56 S T (insert i I))) :
    meet56 S T I = meet56 S T Finset.univ := by
  apply le_antisymm
  · apply le_iInf
    intro j
    apply le_iInf
    intro _
    have he : meet56 S T (insert j I)=meet56 S T I := by
      by_cases hj : j ∈ I
      · rw [Finset.insert_eq_of_mem hj]
      apply Submodule.eq_of_le_of_finrank_le
      · rw [meet_insert56];exact inf_le_left
      · exact h.trans_eq (hu I i j hi hj)
    rw [meet_insert56] at he
    exact inf_eq_left.mp he
  · intro x hx
    simp only [meet56,Submodule.mem_iInf] at hx ⊢
    exact fun j _ => hx j (Finset.mem_univ _)

theorem meet_step56 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V) (Y : Fin r → V)
    (hY : ∀ i, Y i ∈ S) (hgen : Erasures56 S Y c)
    (hu : MeetSym56 S T) (hm : ∀ i, finrank ℂ (T i ⊓ S : Submodule ℂ V)=M)
    (I : Finset (Fin r)) (i j : Fin r) (hi : i ∉ I) (hj : j ∉ insert i I)
    (hc : (insert i I : Finset (Fin r)).card≤c) :
    finrank ℂ (layer34 S T Y (meet56 S T I)) ≤
      finrank ℂ (layer34 S T Y (meet56 S T (insert i I))) + (finrank ℂ S-M)*
        (finrank ℂ (meet56 S T (insert i I))-finrank ℂ (meet56 S T (insert j (insert i I)))) := by
  obtain ⟨e,he,hg⟩ := hgen _ hc
  rw [← hm i, meet_insert56 S T I i]
  apply filter_gain56 S T Y e hY hg _ inf_le_right
    ((T i).map S.mkQ) (meet56 S T I) (fun D hD x hx => hD i x hx)
  intro m
  have hx : e m ∉ I := fun h => he m (Finset.mem_insert_of_mem h)
  have h₁ := hu I (e m) i hx hi
  have h₂ := hu (insert i I) (e m) j (he m) hj
  rw [Finset.insert_comm,meet_insert56 S T (insert (e m) I) i,meet_insert56 S T I (e m)] at h₂
  rw [meet_insert56 S T I (e m),meet_insert56 S T I i] at h₁
  have h₃ := quotient_cut31 ((T i).map S.mkQ)
    (meet56 S T I ⊓ (T (e m)).map S.mkQ)
  omega

#print axioms filter_gain56
#print axioms meet_step56
end
end RectangularH3.FortyEight
