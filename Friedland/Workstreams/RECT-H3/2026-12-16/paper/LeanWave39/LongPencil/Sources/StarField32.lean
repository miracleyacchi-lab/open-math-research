import StarCharge31
import WordMovement31
import Stars31

/-! All crossing products span the pair ambient generically, by a
    simultaneous specialization of the x and y axes. The diagonal is
    allowed in this specialization and already belongs to the radials. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem crosses_full31 (ha : a ≤ r) (hb : b ≤ r) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      ∀ S : Submodule ℂ (Pair31 a b), (∀ i j, crossed31 z i j ∈ S) → S = ⊤) := by
  let x := Fin.castLEEmb ha
  let y := Fin.castLEEmb hb
  let A : Matrix (Fin b × Fin a) (Fin b × Fin a) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
    Matrix.of fun p q => X (.inl (y q.1,.inr p.1)) * X (.inl (x q.2,.inl p.2))
  let z : TripleMarks28 r a b c → ℂ := Sum.elim (fun (i,h) =>
    Sum.elim (fun k => if x k = i then 1 else 0) (fun j => if y j = i then 1 else 0) h) 0
  have he : (A.map (eval z)).col = fun i => Pi.single i (1 : ℂ) := by
    funext ⟨j,k⟩ ⟨m,n⟩
    by_cases h₁ : m = j <;> by_cases h₂ : n = k <;>
      simp [A,z,x.injective.eq_iff,y.injective.eq_iff,h₁,h₂]
  have hi : LinearIndependent ℂ (A.map (eval z)).col := by
    rw [he]
    exact Pi.linearIndependent_single_one _ ℂ
  apply (independent_open28 A z hi).mono
  intro w hw S hs
  have hle : Submodule.span ℂ (Set.range (A.map (eval w)).col) ≤ S.map (flat28 a b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,k⟩,rfl⟩
    refine ⟨_,hs (x k) (y j),?_⟩
    funext ⟨m,n⟩
    simp [A,crossed31,xMark28,yMark28,flat28]
  have hinj : Function.Injective (flat28 a b) := by
    intro f g h
    funext j k
    exact congrFun h (j,k)
  have h := (Submodule.finrank_mono hle).trans
    (Submodule.equivMapOfInjective (flat28 a b) hinj S).finrank_eq.ge
  rw [finrank_span_eq_card hw,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  unfold Pair31
  rw [finrank_pi_fintype]
  simpa [finrank_pi] using h

abbrev EdgeIndex31 (I : Finset (Fin r)) := {p : Fin r × Fin r // p.1 ∈ I ∨ p.2 ∈ I}

def starMatrix31 (u : KernelWord31 r a b c) (I : Finset (Fin r)) :
    Matrix (Fin b × Fin a) ((Fin r ⊕ Fin r) ⊕ EdgeIndex31 I) (MvPolynomial (TripleMarks28 r a b c) ℂ) :=
  Matrix.of fun p => Sum.elim (wordMatrix31 u p)
    (fun q => X (.inl (q.val.2,.inr p.1)) * X (.inl (q.val.1,.inl p.2)))

theorem star_range31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) :
    LinearMap.range ((starMatrix31 u I).map (eval z)).mulVecLin =
      (stars31 u z I).map (flat28 a b) := by
  unfold stars31
  rw [Submodule.map_sup,← word_range31,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  let D := ((starMatrix31 u I).map (eval z)).col
  have he (q : EdgeIndex31 I) :
      flat28 a b (crossed31 z q.val.1 q.val.2) = D (.inr q) := by
    funext ⟨j,k⟩
    simp [D,flat28,crossed31,xMark28,yMark28,starMatrix31]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i|q,rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span
        (Set.mem_range_self (f := ((wordMatrix31 u).map (eval z)).col) i))
    · exact Submodule.mem_sup_right ⟨_,(incident_le31 z I _).mp le_rfl _ _ q.property,he q⟩
  · refine sup_le (Submodule.span_mono ?_) (Submodule.map_le_iff_le_comap.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact ⟨.inl i,rfl⟩
    · apply (incident_le31 _ _ _).mpr
      intro i j h
      apply Submodule.mem_comap.mpr
      exact Submodule.subset_span ⟨.inr ⟨(i,j),h⟩,(he ⟨(i,j),h⟩).symm⟩

theorem star_rank31 (u : KernelWord31 r a b c) (z : TripleMarks28 r a b c → ℂ)
    (I : Finset (Fin r)) : finrank ℂ (stars31 u z I) =
      Gale.rankC ((starMatrix31 u I).map (eval z)) := by
  have hinj : Function.Injective (flat28 a b) := by
    intro f g h
    funext j k
    exact congrFun h (j,k)
  have h := (Submodule.equivMapOfInjective (flat28 a b) hinj (stars31 u z I)).finrank_eq
  rw [← star_range31 u z I] at h
  exact h

#print axioms crosses_full31
#print axioms star_range31
#print axioms star_rank31
end
end RectangularH3.FortyEight


/-! Residual star costs are equal for all labels outside each *fixed*
    set I, on one common open. Only permutations fixing I pointwise
    are used; there is no assumption that the word is fixed by every
    permutation without concomitant movement of the marks. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

theorem incident_move31 (z : TripleMarks28 r a b c → ℂ) (τ : Equiv.Perm (Fin r))
    (I : Finset (Fin r)) (i : Fin r) (ht : ∀ k ∈ I, τ k = k) :
    incident31 (z ∘ moveTriples28 a b c τ) (insert i I) = incident31 z (insert (τ i) I) := by
  have hm (l) : τ l ∈ insert (τ i) I ↔ l ∈ insert i I := by
    rw [Finset.mem_insert, Finset.mem_insert,τ.injective.eq_iff]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · intro h
      have hh : τ l = l := τ.injective (ht _ h)
      rwa [← hh]
    · intro h
      rwa [ht _ h]
  apply le_antisymm
  · apply (incident_le31 _ _ _).mpr
    intro j k hj
    exact (incident_le31 z (insert (τ i) I) _).mp le_rfl (τ j) (τ k)
      (hj.imp (hm j).mpr (hm k).mpr)
  · apply (incident_le31 _ _ _).mpr
    intro j k
    obtain ⟨j,rfl⟩ := τ.surjective j
    obtain ⟨k,rfl⟩ := τ.surjective k
    intro hj
    exact (incident_le31 (z ∘ moveTriples28 a b c τ) (insert i I) _).mp le_rfl j k
      (hj.imp (hm j).mp (hm k).mp)

theorem star_uniform31 (u : KernelWord31 r a b c) (hu : WordSym31 u) :
    Contact.Generic (fun z => ∀ (I : Finset (Fin r)) (i j : Fin r), i ∉ I → j ∉ I →
      finrank ℂ (stars31 u z (insert i I)) = finrank ℂ (stars31 u z (insert j I))) := by
  classical
  apply Contact.generic_forall
  intro I
  apply Contact.generic_forall
  intro i
  apply Contact.generic_forall
  intro j
  let τ := Equiv.swap i j
  let A := starMatrix31 u (insert i I)
  apply ((max_rank28 A).and (OneSided.generic_reindex (moveTriples28 a b c τ) _
    (max_rank28 A))).mono
  rintro z ⟨h₁,h₂⟩ hi hj
  have ht (k) (hk : k ∈ I) : τ k = k :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk))
  have hs : stars31 u (z ∘ moveTriples28 a b c τ) (insert i I) = stars31 u z (insert j I) := by
    unfold stars31
    rw [word_equivariant31 u hu z τ,incident_move31 z τ I i ht,show τ i = j from Equiv.swap_apply_left _ _]
  rw [← hs,star_rank31,star_rank31]
  exact le_antisymm (h₂ z) (h₁ _)

#print axioms incident_move31
#print axioms star_uniform31
end
end RectangularH3.FortyEight


/-! Strict cost gap. If every tangent maps onto the missing pair
    quotient then the actual Jacobian contains every labelled slice.
    A third-axis basis suffices to finish; no total-cost count is used. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H w : ℕ}

def tag31 (a b : ℕ) (v : Fin c → ℂ) :
    Pair31 a b →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) :=
  ∑ k, v k • thirdSlice28 a b k

theorem tag_apply31 (v : Fin c → ℂ) (Y : Pair31 a b) (x : Fin a) (j : Fin b) (k : Fin c) :
    tag31 a b v Y (x,j,k) = v k * Y j x := by
  simp [tag31,LinearMap.sum_apply,Finset.sum_apply,thirdSlice28,mul_ite]

theorem tag_tangent31 (z : TripleMarks28 r a b c → ℂ) (i : Fin r) :
    LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ≤
      (jacImage28 z).comap (tag31 a b (zMark29 z i)) := by
  rintro _ ⟨⟨f,g⟩,rfl⟩
  let v : Vel28 r a b c → ℂ := fun (l,s) =>
    if l=i then s.elim f (Sum.elim g 0) else 0
  refine ⟨v,?_⟩
  funext ⟨x,j,k⟩
  change ((jac28 r a b c).map (eval z)).mulVec v (x,j,k) = _
  rw [jac_action28,Finset.sum_eq_single i]
  · rw [tag_apply31]
    simp [v,pairMap28,zMark29]
    ring
  · intro l _ hl
    simp [v,hl]
  · simp

theorem tagged_full31 (z : TripleMarks28 r a b c → ℂ)
    (t : Fin c ↪ Fin r) (ht : LinearIndependent ℂ (zMark29 z ∘ t))
    (h : ∀ i Y, tag31 a b (zMark29 z (t i)) Y ∈ jacImage28 z) :
    Function.Surjective ((jac28 r a b c).map (eval z)).mulVec := by
  have he : Submodule.span ℂ (Set.range (zMark29 z ∘ t)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card ht,finrank_pi]
  have hs (k : Fin c) (Y : Pair31 a b) : thirdSlice28 a b k Y ∈ jacImage28 z := by
    let T : (Fin c → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) :=
      ∑ l, (LinearMap.proj l).smulRight (thirdSlice28 a b l Y)
    have hT : Submodule.span ℂ (Set.range (zMark29 z ∘ t)) ≤ (jacImage28 z).comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_comap.mpr
      simpa only [T,tag31,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.smulRight_apply,LinearMap.proj_apply,Function.comp_apply] using h i Y
    rw [he] at hT
    have hY := Submodule.mem_comap.mp (hT (show Pi.single k (1 : ℂ) ∈ (⊤ : Submodule ℂ (Fin c → ℂ)) from trivial))
    simpa [T,LinearMap.sum_apply,Pi.single_apply,ite_smul] using hY
  intro Y
  change Y ∈ jacImage28 z
  rw [← by_third_slices28 Y]
  exact (jacImage28 z).sum_mem (fun k _ => hs k _)

theorem word_missing31 (hs : Strict a b c) (hf : ¬ SpanAt a b c)
    (u : KernelWord31 (expected a b c) a b c) (hu : WordKer31 u)
    (hd : Contact.Generic (fun z => finrank ℂ (wordSpace31 u z) = expected a b c+H))
    (hw : Contact.Generic (fun z => ∀ i, finrank ℂ
      ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (wordSpace31 u z).mkQ) = w)) :
    H+w < deficit a b c := by
  obtain ⟨t,_,_⟩ := owner_partition28 (strict_labels28 hs).le
  obtain ⟨z,⟨⟨hz,hc⟩,hm⟩,ht⟩ := (((hd.and hw).and
    (max_rank28 (jac28 (expected a b c) a b c))).and (z_marks29 t le_rfl)).nonempty
  let S := wordSpace31 u z
  have htrue : S ≤ trueSpace28 z := by
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    exact true_component28 z j _ (hu z)
  by_contra! hn
  unfold deficit at hn
  apply hf
  apply actual_surjective28.mpr
  refine ⟨z,tagged_full31 z t ht ?_⟩
  intro i Y
  let T := LinearMap.range (pairMap28 (z ∘ Sum.inl) (t i))
  have htop : S ⊔ T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have e : finrank ℂ (S ⊔ T : Submodule ℂ (Pair31 a b)) = w + (expected a b c + H) :=
      (quotient_sum31 S T).symm.trans (congrArg₂ Nat.add (hc (t i)) hz)
    have he : finrank ℂ (Pair31 a b) = a*b := by
      unfold Pair31
      rw [finrank_pi_fintype]
      simp [Nat.mul_comm b a]
    rw [he,e]
    omega
  have hall : S ⊔ T ≤ (jacImage28 z).comap (tag31 a b (zMark29 z (t i))) := by
    refine sup_le ?_ (tag_tangent31 z (t i))
    intro X hx
    apply Submodule.mem_comap.mpr
    unfold tag31
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro k _
    exact (jacImage28 z).smul_mem _ (slice_contact28 z hm k (htrue hx))
  exact hall (show Y ∈ S ⊔ T by rw [htop]; trivial)

#print axioms tag_apply31
#print axioms tag_tangent31
#print axioms tagged_full31
#print axioms word_missing31
end
end RectangularH3.FortyEight

/-! Triangular upper bound on the missing pair rank. If the generic
    single-label cost is w, strict submodularity at each proper fixed
    set of touched labels gives 2*(E-H) <= w*(w+1), independent of the
    numerical owner/transport tests. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r H M w : ℕ}

theorem star_limit31 (u : KernelWord31 r a b c) (hu : WordSym31 u)
    (ha : a ≤ r) (hb : b ≤ r)
    (hd : Contact.Generic (fun z => finrank ℂ (wordSpace31 u z) = r+H))
    (hw : Contact.Generic (fun z => ∀ i, finrank ℂ
      ((LinearMap.range (pairMap28 (z ∘ Sum.inl) i)).map (wordSpace31 u z).mkQ) ≤ w)) :
    2 * (a*b) ≤ 2*(r + H) + w*(w+1) := by
  obtain ⟨z,⟨⟨hz,hcost⟩,hs⟩,hfull⟩ :=
    (((hd.and hw).and (star_uniform31 u hu)).and (crosses_full31 ha hb)).nonempty
  let T := fun i => incident31 z {i}
  have hi (i) (_ : i ∉ (∅ : Finset (Fin r))) : finrank ℂ (stars31 u z (insert i ∅)) ≤
      finrank ℂ (stars31 u z ∅) + w := by
    rw [stars_insert31,stars_empty31,← quotient_sum31]
    rw [Nat.add_comm]
    exact Nat.add_le_add_left ((Submodule.finrank_mono
      (Submodule.map_mono (incident_tangent31 z i))).trans (hcost i)) _
  have h := star_charge31 (stars31 u z) T (stars_insert31 u z) hs
    (stars_cross31 u z hfull) ∅ hi
  rw [stars_empty31,hz] at h
  have he : finrank ℂ (Pair31 a b) = a*b := by
    unfold Pair31
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  rwa [he] at h

theorem word_star_window31 (hs : Strict a b c) (hfail : ¬ SpanAt a b c) :
    ∃ H M, WordWindow31 a b c H M ∧ H+(L a b-M) < deficit a b c ∧
      2 ≤ L a b-M ∧ 2*(deficit a b c-H) ≤ (L a b-M)*(L a b-M+1) := by
  obtain ⟨u,H,M,hu,hk,hwin,hg⟩ := word_movement31 hs hfail
  have hb := (hs.ordered₂.trans (strict_labels28 hs)).le
  have h := star_limit31 (w := L a b-M) u hu (hs.ordered₁.trans hb) hb
    (hg.mono (fun _ h => h.1)) (hg.mono (fun _ h i => (h.2.2 i).le))
  have hgap := word_missing31 hs hfail u hk (hg.mono (fun _ p => p.1))
    (hg.mono (fun _ p => p.2.2))
  refine ⟨H,M,hwin,hgap,?_,?_⟩
  · by_contra! hn
    unfold deficit at hgap
    rcases (show L a b-M = 0 ∨ L a b-M = 1 by omega) with e|e <;>
      rw [e] at h <;> omega
  · unfold deficit
    omega

#print axioms star_limit31
#print axioms word_star_window31
end
end RectangularH3.FortyEight
