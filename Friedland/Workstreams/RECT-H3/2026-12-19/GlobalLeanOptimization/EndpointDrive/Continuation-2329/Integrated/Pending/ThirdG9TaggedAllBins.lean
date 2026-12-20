import ThirdG9TaggedPairedBins

namespace RectangularH3.ThirdG9

private theorem tMass_append {S : Type*} (w : S → ℕ) (x y : List S) :
    taggedStarMass w (x++y) = taggedStarMass w x + taggedStarMass w y := by
  simp [taggedStarMass, List.sum_append]

/-- Take weight k across the original ordered donor blocks. Only the final
block can be sliced; spill preserves the remainder's original tags. -/
theorem cut_tagged_donor_blocks {S : Type*} (w : S → ℕ) (T : ℕ)
    (blocks : List (List S)) (k : ℕ)
    (hBlocks : ∀ q ∈ blocks, TaggedStarsComplete w q ∧ taggedStarMass w q ≤ T)
    (hk : k≤taggedStarMass w blocks.flatten) :
    ∃ part spill : List S, ∃ more : List (List S),
      blocks.flatten.Perm (part ++ (spill ++ more.flatten)) ∧
      taggedStarMass w part=k ∧ taggedStarMass w spill≤T ∧
      ∀ q ∈ more, TaggedStarsComplete w q ∧ taggedStarMass w q≤T := by
  induction blocks generalizing k with
  | nil =>
    have hk₀ : k=0 := by simpa [taggedStarMass] using hk
    subst k
    exact ⟨[],[],[],List.Perm.refl _,rfl,Nat.zero_le _,by simp⟩
  | cons q qs ih =>
    have hq := hBlocks q List.mem_cons_self
    have hqs := fun z hz => hBlocks z (List.mem_cons_of_mem _ hz)
    by_cases hc : k ≤ taggedStarMass w q
    · obtain ⟨l,r,hp,hl⟩ := hq.1 _ hc
      have hp' := tagged_star_mass_perm w hp
      rw [tMass_append] at hp'
      refine ⟨l,r,qs,?_,hl,by omega,hqs⟩
      simpa only [List.flatten_cons,List.append_assoc] using hp.append_right qs.flatten
    · rw [List.flatten_cons,tMass_append] at hk
      obtain ⟨p,s,z,hp,he,hs,hz⟩ := ih (k-taggedStarMass w q) hqs (by omega)
      refine ⟨q++p,s,z,?_,?_,hs,hz⟩
      · simpa only [List.flatten_cons,List.append_assoc] using hp.append_left q
      · rw [tMass_append,he]
        omega

/-- Capacity-at-least-T is the literal G9 Step B no-double-boundary rule:
the spill of one donor, already used at the preceding boundary, is wholly
consumed before another donor may be cut. All output bins preserve their
actual star labels (by a permutation of the original tagged data). -/
theorem allocate_all_tagged_bins {S : Type*} (w : S → ℕ) (T : ℕ)
    (needs : List ℕ) (spill : List S) (blocks : List (List S))
    (hspill : taggedStarMass w spill ≤ T)
    (hBlocks : ∀ q ∈ blocks, TaggedStarsComplete w q ∧ taggedStarMass w q ≤ T)
    (hNeeds : ∀ d ∈ needs, T ≤ d)
    (hTotal : needs.sum ≤ taggedStarMass w (spill ++ blocks.flatten)) :
    ∃ bins : List (List S), ∃ leftover : List S,
      (spill ++ blocks.flatten).Perm (bins.flatten ++ leftover) ∧
      List.Forall₂ (fun d part => taggedStarMass w part = d) needs bins := by
  induction needs generalizing spill blocks with
  | nil =>
    exact ⟨[],spill++blocks.flatten,List.Perm.refl _,List.Forall₂.nil⟩
  | cons d ds ih =>
    have hd : taggedStarMass w spill≤d :=
      hspill.trans (hNeeds d List.mem_cons_self)
    rw [List.sum_cons,tMass_append] at hTotal
    obtain ⟨part,carry,more,hp,hpart,hcarry,hmore⟩ :=
      cut_tagged_donor_blocks w T blocks (d-taggedStarMass w spill) hBlocks (by omega)
    have hrest := tagged_star_mass_perm w hp
    rw [tMass_append,hpart] at hrest
    obtain ⟨tail,left,htail,hb⟩ := ih carry more hcarry hmore
      (fun a ha => hNeeds a (List.mem_cons_of_mem _ ha)) (by omega)
    have hmass : taggedStarMass w (spill++part)=d := by
      rw [tMass_append,hpart]
      omega
    refine ⟨(spill++part)::tail,left,?_,List.Forall₂.cons hmass hb⟩
    have hh := (hp.append_left spill).trans (by
      simpa only [List.append_assoc] using htail.append_left (spill++part))
    simpa only [List.flatten_cons,List.append_assoc] using hh

#print axioms cut_tagged_donor_blocks
#print axioms allocate_all_tagged_bins
end RectangularH3.ThirdG9
