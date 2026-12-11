import ResearchVerification.Friedland.SquareH2.SatelliteSectorAccounting

/-! Symbolic classification of every finite fiber of the actual
sector map. The numerical sector IDs have gaps; those gaps are
empty sectors, not extra point labels. A pure sector has one ordered
macro pair, a full jet has three, and the final jet has four. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers

open SatelliteSquareLayout SatelliteSquareSupport SatelliteSectorAccounting
open scoped BigOperators Nat Classical

abbrev Key (L : Layout) := Pair L ⊕ Block L

def key (L : Layout) (p : Pair L) : Key L :=
  if p.1=anchorBlock L then
    if p.2=anchorBlock L then .inr (residualBlock L)
    else if isSatellite L p.2 then .inr p.2 else .inl p
  else if p.2=anchorBlock L then
    if isSatellite L p.1 then .inr p.1 else .inl p
  else if p.1=p.2 ∧ isSatellite L p.1 then .inr p.1 else .inl p

def encode (L : Layout) : Key L → ℕ
  | .inl p =>
    if p.1=anchorBlock L ∨ p.2=anchorBlock L then
      late (blocks L) p.1.val p.2.val
    else early (blocks L) p.1.val p.2.val
  | .inr b => jet (blocks L) b.val

theorem anchor_iff (L : Layout) (b : Block L) :
    b=anchorBlock L ↔ b.val=0 := by
  constructor
  · intro H
    rw [H]
    rfl
  · intro H
    apply Fin.ext
    exact H

theorem residual_val (L : Layout) :
    (residualBlock L).val=blocks L-1 := by
  change L.ordinary+L.full+1 = L.ordinary+L.full+2-1
  omega

theorem residual_isSatellite (L : Layout) : isSatellite L (residualBlock L) := by
  change L.ordinary < L.ordinary+L.full+1
  omega

theorem sat_ne_anchor (L : Layout) (b : Block L) (hb : isSatellite L b) :
    b≠anchorBlock L := by
  intro H
  rw [H] at hb
  change L.ordinary < 0 at hb
  omega

/-- Early encodings are injective on the actual bounded pairs. -/
theorem early_injective (L : Layout) :
    Function.Injective (fun p : Pair L => early (blocks L) p.1.val p.2.val) := by
  intro p q H
  change p.1.val*blocks L+p.2.val=q.1.val*blocks L+q.2.val at H
  have h₁ := p.2.isLt
  have h₂ := q.2.isLt
  have hfst : p.1=q.1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hp|hq
    · have hlt : p.1.val+1 ≤ q.1.val := by
        change p.1.val < q.1.val at hp
        omega
      have hm := Nat.mul_le_mul_right (blocks L) hlt
      rw [Nat.add_mul,one_mul] at hm
      omega
    · have hlt : q.1.val+1 ≤ p.1.val := by
        change q.1.val < p.1.val at hq
        omega
      have hm := Nat.mul_le_mul_right (blocks L) hlt
      rw [Nat.add_mul,one_mul] at hm
      omega
  have hsnd : p.2=q.2 := by
    apply Fin.ext
    rw [hfst] at H
    omega
  exact Prod.ext hfst hsnd

theorem encode_pure_lt (L : Layout) (p : Pair L) :
    encode L (.inl p) < jet (blocks L) 0 := by
  change (if p.1=anchorBlock L ∨ p.2=anchorBlock L then
    late (blocks L) p.1.val p.2.val
    else early (blocks L) p.1.val p.2.val) < jet (blocks L) 0
  split_ifs
  · exact late_lt _ _ _ p.1.isLt p.2.isLt
  · have H := late_lt (blocks L) p.1.val p.2.val p.1.isLt p.2.isLt
    unfold late at H
    omega

theorem encode_injective (L : Layout) : Function.Injective (encode L) := by
  intro p q H
  rcases p with p|p <;> rcases q with q|q
  · apply congrArg Sum.inl
    change (if p.1=anchorBlock L ∨ p.2=anchorBlock L then late (blocks L) p.1.val p.2.val
      else early (blocks L) p.1.val p.2.val)=
      (if q.1=anchorBlock L ∨ q.2=anchorBlock L then late (blocks L) q.1.val q.2.val
      else early (blocks L) q.1.val q.2.val) at H
    split_ifs at H
    · apply early_injective L
      change early (blocks L) p.1.val p.2.val =
        early (blocks L) q.1.val q.2.val
      unfold late at H
      omega
    · have h := early_lt (blocks L) q.1.val q.2.val q.1.isLt q.2.isLt
      unfold late at H
      omega
    · have h := early_lt (blocks L) p.1.val p.2.val p.1.isLt p.2.isLt
      unfold late at H
      omega
    · exact early_injective L H
  · have hp := encode_pure_lt L p
    change encode L (.inl p)=jet (blocks L) q.val at H
    rw [H] at hp
    unfold jet at hp
    omega
  · have hq := encode_pure_lt L q
    change jet (blocks L) p.val=encode L (.inl q) at H
    rw [← H] at hq
    unfold jet at hq
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    change jet (blocks L) p.val=jet (blocks L) q.val at H
    unfold jet at H
    omega

theorem home_encode (L : Layout) (p : Pair L) :
    (homePair L p).val=encode L (key L p) := by
  rcases p with ⟨i,j⟩
  change home (blocks L) L.ordinary i.val j.val=_
  have hA : (anchorBlock L).val=0 := rfl
  by_cases hi : i=anchorBlock L
  · subst i
    by_cases hj : j=anchorBlock L
    · subst j
      change jet (blocks L) (blocks L-1)=jet (blocks L) (residualBlock L).val
      rw [residual_val]
    · have hj0 : j.val≠0 := fun H => hj ((anchor_iff L j).mpr H)
      by_cases hs : isSatellite L j
      · have H : L.ordinary < j.val := hs
        rw [show key L (anchorBlock L,j)=.inr j from by simp [key,hj,hs]]
        change home (blocks L) L.ordinary (anchorBlock L).val j.val=jet (blocks L) j.val
        simp [home,hA,hj0,H]
      · have H : ¬L.ordinary < j.val := hs
        rw [show key L (anchorBlock L,j)=.inl (anchorBlock L,j) from by simp [key,hj,hs]]
        change home (blocks L) L.ordinary (anchorBlock L).val j.val=
          (if anchorBlock L=anchorBlock L ∨ j=anchorBlock L then
            late (blocks L) (anchorBlock L).val j.val
          else early (blocks L) (anchorBlock L).val j.val)
        simp [home,hA,hj0,H]
  · have hi0 : i.val≠0 := fun H => hi ((anchor_iff L i).mpr H)
    by_cases hj : j=anchorBlock L
    · subst j
      by_cases hs : isSatellite L i
      · have H : L.ordinary < i.val := hs
        rw [show key L (i,anchorBlock L)=.inr i from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val (anchorBlock L).val=jet (blocks L) i.val
        simp [home,hA,hi0,H]
      · have H : ¬L.ordinary < i.val := hs
        rw [show key L (i,anchorBlock L)=.inl (i,anchorBlock L) from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val (anchorBlock L).val=
          (if i=anchorBlock L ∨ anchorBlock L=anchorBlock L then
            late (blocks L) i.val (anchorBlock L).val
          else early (blocks L) i.val (anchorBlock L).val)
        simp [home,hA,hi0,H]
    · have hj0 : j.val≠0 := fun H => hj ((anchor_iff L j).mpr H)
      have he : i.val=j.val ↔ i=j := ⟨Fin.ext,congrArg Fin.val⟩
      by_cases hjet : i=j ∧ isSatellite L i
      · obtain ⟨rfl,hs⟩ := hjet
        have H : L.ordinary < i.val := hs
        rw [show key L (i,i)=.inr i from by simp [key,hi,hs]]
        change home (blocks L) L.ordinary i.val i.val=jet (blocks L) i.val
        simp [home,hi0,H]
      · have H : ¬(i.val=j.val ∧ L.ordinary < i.val) :=
          fun H => hjet ⟨he.mp H.1,H.2⟩
        rw [show key L (i,j)=.inl (i,j) from by simp [key,hi,hj,hjet]]
        change home (blocks L) L.ordinary i.val j.val=
          (if i=anchorBlock L ∨ j=anchorBlock L then
            late (blocks L) i.val j.val else early (blocks L) i.val j.val)
        simp [home,hi0,hj0,H,hi,hj]

theorem home_eq_iff (L : Layout) (p q : Pair L) :
    homePair L p=homePair L q ↔ key L p=key L q := by
  constructor
  · intro H
    apply encode_injective L
    rw [← home_encode,← home_encode,H]
  · intro H
    apply Fin.ext
    rw [home_encode,home_encode,H]

theorem pure_key (L : Layout) (p q : Pair L) (H : key L p=.inl q) :
    p=q := by
  unfold key at H
  split_ifs at H <;> simp_all

theorem pure_fiber (L : Layout) (p q : Pair L) (H : key L p=.inl p) :
    homePair L q=homePair L p ↔ q=p := by
  rw [home_eq_iff,H]
  constructor
  · exact pure_key L q p
  · rintro rfl
    exact H

theorem pure_not_anchor_diag (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    ¬(p.1=anchorBlock L ∧ p.2=anchorBlock L) := by
  rintro ⟨hi,hj⟩
  simp [key,hi,hj] at H

theorem pure_not_anchor_sat (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    ¬(p.1=anchorBlock L ∧ isSatellite L p.2) ∧
      ¬(p.2=anchorBlock L ∧ isSatellite L p.1) := by
  constructor
  · rintro ⟨hi,hs⟩
    have hn := sat_ne_anchor L p.2 hs
    simp [key,hi,hn,hs] at H
  · rintro ⟨hj,hs⟩
    have hn := sat_ne_anchor L p.1 hs
    simp [key,hj,hn,hs] at H

theorem pure_diag_ordinary (L : Layout) (i : Block L)
    (H : key L (i,i)=.inl (i,i)) : isOrdinary L i := by
  have hn : i≠anchorBlock L := by
    intro hi
    simp [key,hi] at H
  have h0 : i.val≠0 := fun H => hn ((anchor_iff L i).mpr H)
  have hs : ¬isSatellite L i := by
    intro hs
    simp [key,hn,hs] at H
  change ¬L.ordinary < i.val at hs
  exact ⟨by omega,by omega⟩

theorem pure_earlier (L : Layout) (p : Pair L) (H : key L p=.inl p) :
    (homePair L p).val+1 < sectorCount L := by
  rw [home_encode,H]
  have h := encode_pure_lt L p
  have hN : 2 ≤ blocks L := by unfold blocks; omega
  unfold sectorCount jet at *
  omega

theorem jet_key_satellite (L : Layout) (p : Pair L) (S : Block L)
    (H : key L p=.inr S) : isSatellite L S := by
  unfold key at H
  split_ifs at H <;> simp_all
  all_goals first
    | exact residual_isSatellite L
    | rw [← H]; exact residual_isSatellite L
    | aesop

/-- The exact fiber of a jet sector. Only the residual jet also
contains the anchor diagonal. -/
theorem jet_key_iff (L : Layout) (S : Block L) (hs : isSatellite L S)
    (p : Pair L) :
    key L p=.inr S ↔
      p=(S,S) ∨ p=(anchorBlock L,S) ∨ p=(S,anchorBlock L) ∨
        (S=residualBlock L ∧ p=(anchorBlock L,anchorBlock L)) := by
  rcases p with ⟨i,j⟩
  have hSa := sat_ne_anchor L S hs
  have hAS : anchorBlock L ≠ S := Ne.symm hSa
  by_cases hi : i=anchorBlock L
  · subst i
    by_cases hj : j=anchorBlock L
    · subst j
      simp_all [key]; aesop
    · by_cases hjs : isSatellite L j
      · simp_all [key]
      · have hjS : j≠S := fun H => hjs (H.symm ▸ hs)
        simp_all [key]
  · by_cases hj : j=anchorBlock L
    · subst j
      by_cases his : isSatellite L i
      · simp_all [key]
      · have hiS : i≠S := fun H => his (H.symm ▸ hs)
        simp_all [key]
    · by_cases hij : i=j
      · subst j
        by_cases his : isSatellite L i
        · simp_all [key]
        · have hiS : i≠S := fun H => his (H.symm ▸ hs)
          simp_all [key]
      · have h : ¬(i=j ∧ isSatellite L i) := fun H => hij H.1
        simp_all [key]; aesop

theorem jet_self (L : Layout) (S : Block L) (hs : isSatellite L S) :
    key L (S,S)=.inr S :=
  (jet_key_iff L S hs (S,S)).mpr (Or.inl rfl)

theorem jet_fiber (L : Layout) (S : Block L) (hs : isSatellite L S)
    (p : Pair L) :
    homePair L p=sector L S S ↔
      p=(S,S) ∨ p=(anchorBlock L,S) ∨ p=(S,anchorBlock L) ∨
        (S=residualBlock L ∧ p=(anchorBlock L,anchorBlock L)) := by
  change homePair L p=homePair L (S,S) ↔ _
  rw [home_eq_iff,jet_self L S hs,jet_key_iff L S hs]

theorem full_earlier (L : Layout) (q : Fin L.full) :
    (sector L (fullBlock L q) (fullBlock L q)).val+1 < sectorCount L := by
  have hs : isSatellite L (fullBlock L q) := by
    change L.ordinary < L.ordinary+1+q.val
    omega
  change (homePair L (fullBlock L q,fullBlock L q)).val+1 <_
  rw [home_encode,jet_self L _ hs]
  change jet (blocks L) (L.ordinary+1+q.val)+1 <_
  unfold sectorCount jet blocks
  have hq := q.isLt
  omega

theorem final_value (L : Layout) :
    (sector L (residualBlock L) (residualBlock L)).val+1=sectorCount L := by
  change (homePair L (residualBlock L,residualBlock L)).val+1=_
  rw [home_encode,jet_self L _ (residual_isSatellite L)]
  change jet (blocks L) (residualBlock L).val+1=_
  rw [residual_val]
  rfl

/-- The exact push-sum on an empty fiber. -/
theorem push_empty (L : Layout) (s : Sector L) (g : Pair L → ℤ)
    (H : ∀ p,homePair L p≠s) :
    push (homePair L) g s=0 := by
  unfold push
  simp [H]

theorem push_pure (L : Layout) (p : Pair L) (g : Pair L → ℤ)
    (H : key L p=.inl p) :
    push (homePair L) g (homePair L p)=g p := by
  classical
  unfold push
  simp_rw [pure_fiber L p _ H]
  simp

/-- The four indicators are disjoint; this is why the signed charge
of a satellite diagonal may be added before truncating. -/
theorem push_jet (L : Layout) (S : Block L) (hs : isSatellite L S)
    (g : Pair L → ℤ) :
    push (homePair L) g (sector L S S)=
      g (S,S)+g (anchorBlock L,S)+g (S,anchorBlock L)+
        (if S=residualBlock L then g (anchorBlock L,anchorBlock L) else 0) := by
  classical
  let A := anchorBlock L
  have hn : S≠A := sat_ne_anchor L S hs
  have H (p : Pair L) :
      (if homePair L p=sector L S S then g p else 0)=
        (if p=(S,S) then g p else 0)+
        (if p=(A,S) then g p else 0)+
        (if p=(S,A) then g p else 0)+
        (if S=residualBlock L ∧ p=(A,A) then g p else 0) := by
    simp only [jet_fiber L S hs]
    change (if p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
      (S=residualBlock L ∧ p=(A,A)) then g p else 0)=_
    by_cases h₁ : p=(S,S)
    · have h₂ : p≠(A,S) := fun h => hn (congrArg Prod.fst (h₁.symm.trans h))
      have h₃ : p≠(S,A) := fun h => hn (congrArg Prod.snd (h₁.symm.trans h))
      have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
        fun h => hn (congrArg Prod.fst (h₁.symm.trans h.2))
      have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
          (S=residualBlock L ∧ p=(A,A)) := Or.inl h₁
      simp only [if_pos hp,if_pos h₁,if_neg h₂,if_neg h₃,if_neg h₄,add_zero]
    · by_cases h₂ : p=(A,S)
      · have h₃ : p≠(S,A) := fun h => hn (congrArg Prod.snd (h₂.symm.trans h))
        have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
          fun h => hn (congrArg Prod.snd (h₂.symm.trans h.2))
        have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
            (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inl h₂)
        simp only [if_pos hp,if_neg h₁,if_pos h₂,if_neg h₃,if_neg h₄,zero_add,add_zero]
      · by_cases h₃ : p=(S,A)
        · have h₄ : ¬(S=residualBlock L ∧ p=(A,A)) :=
            fun h => hn (congrArg Prod.fst (h₃.symm.trans h.2))
          have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
              (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inr (Or.inl h₃))
          simp only [if_pos hp,if_neg h₁,if_neg h₂,if_pos h₃,if_neg h₄,zero_add,add_zero]
        · by_cases h₄ : S=residualBlock L ∧ p=(A,A)
          · have hp : p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
                (S=residualBlock L ∧ p=(A,A)) := Or.inr (Or.inr (Or.inr h₄))
            simp only [if_pos hp,if_neg h₁,if_neg h₂,if_neg h₃,if_pos h₄,zero_add]
          · have hp : ¬(p=(S,S) ∨ p=(A,S) ∨ p=(S,A) ∨
                (S=residualBlock L ∧ p=(A,A))) := by
              rintro (h|h|h|h)
              · exact h₁ h
              · exact h₂ h
              · exact h₃ h
              · exact h₄ h
            simp only [if_neg hp,if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄,zero_add]
  unfold push
  simp_rw [H]
  simp only [Finset.sum_add_distrib]
  have Hlast :
      (∑ p : Pair L,if S=residualBlock L ∧ p=(A,A) then g p else 0)=
        if S=residualBlock L then g (A,A) else 0 := by
    split <;> rename_i H'
    · simp [H']
    · simp [H']
  rw [Hlast]
  simp [A]

#print axioms encode_injective
#print axioms home_eq_iff
#print axioms jet_fiber
#print axioms push_jet

end ResearchVerification.Friedland.SquareH2.SatelliteSectorFibers
