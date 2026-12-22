import CenteredDemand127

/-! Each derivative is a single sparse charge of 1+(b-s) donor
coefficients plus the actual s successor coefficients. The pure and
mixed lists use the same matrix correction theorem. -/
namespace RectangularH3.Centered
open Packet
noncomputable section
variable {a b c r m s kc q d : ℕ} {S : Scheme a r}

namespace OrderedPacket
variable (P : OrderedPacket S b m s kc q d)

def selectedColor (v : Fin m) (j : Fin d) : Fin a :=
  if v.val < kc then S.color (min (P.D v) (P.D (P.selected v j)))
  else if (P.selected v j).val < kc then S.color (P.D v) else S.color (P.D (P.selected v j))

def chosenPrice (v : Fin m) (j : Fin d) : ℕ :=
  S.motion.cost (P.D v) (P.D (P.selected v j))

def polarity (v : Fin m) (i : Fin m) : ℂ :=
  if kc ≤ v.val ∧ i.val < kc then -1 else 1

theorem as_tail (v : Fin m) (h : kc ≤ v.val) : S.tail (P.D v) = true := by
  rw [P.tail_eq,decide_eq_true_eq]
  exact h

theorem as_core (v : Fin m) (h : v.val < kc) : S.tail (P.D v) = false := by
  rw [P.tail_eq,decide_eq_false_iff_not]
  omega

theorem chosen_live (v : Fin m) (j : Fin d) :
    S.motion.active (P.D v) (P.D (P.selected v j)) (P.chosenPrice v j) =
      polarity (kc:=kc) v (P.selected v j) • axis (P.selectedColor v j) := by
  rw [Motion.active,if_pos ⟨P.D.injective.ne (P.selected_ne v j),rfl⟩]
  by_cases hc : v.val < kc
  · have ht := P.selected_core v hc j
    rw [(S.core_pair (P.as_core v hc) (P.as_core _ ht) (P.D.injective.ne (P.selected_ne v j).symm)).2]
    simp [polarity,selectedColor,hc,Nat.not_le_of_gt hc]
  have hc' : kc ≤ v.val := by omega
  by_cases ht : (P.selected v j).val < kc
  · rw [(S.tail_core (P.as_tail v hc') (P.as_core _ ht)).2]
    simp [polarity,selectedColor,hc,hc',ht]
  have ht' : kc ≤ (P.selected v j).val := by omega
  have h := P.ordered _ _ (P.selected_prior v hc' j ht')
  rw [(S.tail_pair (P.as_tail v hc') (P.as_tail _ ht') h.ne.symm).2,min_eq_right h.le]
  simp [polarity,selectedColor,hc,ht]

def correctionScale (v : Fin m) (j : Fin d) (l : Fin (b-s)) : ℂ :=
  if kc ≤ v.val ∧ (P.selected v j).val < kc ∧ (P.correction v l).val < kc then -1 else 0

theorem correction_live (v : Fin m) (j : Fin d) (l : Fin (b-s)) :
    ((P.D (P.correction v l)) ≠ P.D v →
      P.chosenPrice v j ≤ S.motion.cost (P.D v) (P.D (P.correction v l))) ∧
    S.motion.active (P.D v) (P.D (P.correction v l)) (P.chosenPrice v j) =
      P.correctionScale v j l • axis (P.selectedColor v j) := by
  let z := P.correction v l
  have hz : z ∉ Set.range (P.selected v) := P.correction_away v l
  have zunfold : P.correction v l = z := rfl
  by_cases he : z = v
  · have hn : ¬ (kc ≤ v.val ∧ (P.selected v j).val < kc ∧ v.val < kc) := by omega
    simp [zunfold,he,Motion.active,correctionScale,hn]
  have hy : P.D z ≠ P.D v := P.D.injective.ne he
  have last_zero (h : P.chosenPrice v j < S.motion.cost (P.D v) (P.D z))
      (hn : ¬(kc ≤ v.val ∧ (P.selected v j).val < kc ∧ z.val < kc)) :
      ((P.D z ≠ P.D v) → P.chosenPrice v j ≤ S.motion.cost (P.D v) (P.D z)) ∧
      S.motion.active (P.D v) (P.D z) (P.chosenPrice v j) =
        P.correctionScale v j l • axis (P.selectedColor v j) := by
    exact ⟨fun _ => h.le,by simp [Motion.active,h.ne.symm,correctionScale,zunfold,hn]⟩
  rw [zunfold]
  by_cases hc : v.val < kc
  · have selc := P.selected_core v hc j
    have hc' := P.as_core v hc
    have sc := P.as_core _ selc
    have ht (x : S.tail (P.D z) = false) : P.D (P.selected v j) < P.D z := by
      apply P.ordered
      by_contra! hn
      exact hz (P.earlier_core_mem v z hc he j hn)
    exact last_zero (S.later_core hc' sc (P.D.injective.ne (P.selected_ne v j).symm) hy ht)
      (fun h => (Nat.not_le_of_gt hc) h.1)
  have vtail : kc ≤ v.val := by omega
  by_cases hs : (P.selected v j).val < kc
  · have hh (hh : S.tail (P.D z) = true) : P.D v ≤ P.D z := by
      have ztail : kc ≤ z.val := by
        by_contra! hn
        have hz' := P.as_core z hn
        rw [hz'] at hh
        contradiction
      by_cases heq : v = z
      · rw [heq]
      have hh' : v < z := by
        by_contra! hn
        exact hz (P.prior_tail_mem v z vtail ztail (lt_of_le_of_ne hn he))
      exact (P.ordered _ _ hh').le
    have hp : P.chosenPrice v j = 3*r+1+2*(P.D v).val :=
      (S.tail_core (P.as_tail v vtail) (P.as_core _ hs)).1
    simp only [hp,selectedColor,if_neg hc,correctionScale,zunfold,vtail,hs,true_and]
    exact S.mixture (P.as_tail v vtail) hh |>.imp id (fun u => by
      rw [u]
      by_cases hz' : z.val < kc
      · simp [P.as_core z hz',hz']
      have hz'' : kc ≤ z.val := by omega
      simp [P.as_tail z hz'',hz'])
  have hs' : kc ≤ (P.selected v j).val := by omega
  have hlt := P.ordered _ _ (P.selected_prior v vtail j hs')
  have ht (hh : S.tail (P.D z) = true) : P.D (P.selected v j) < P.D z := by
    have ztail : kc ≤ z.val := by
      by_contra! hn
      have hz' := P.as_core z hn
      rw [hz'] at hh
      contradiction
    by_cases ht' : z < v
    · exact (hz (P.prior_tail_mem v z vtail ztail ht')).elim
    exact hlt.trans_le ((P.ordered _ _ (lt_of_le_of_ne (le_of_not_gt ht') (Ne.symm he))).le)
  exact last_zero (S.later_tail (P.as_tail v vtail) (P.as_tail _ hs') hlt hy ht)
    (fun h => hs h.2.1)

def source (v : Fin m) (j : Fin d) : Fin (b-s+1) ↪ Fin m where
  toFun := Fin.lastCases (P.selected v j) (P.correction v)
  inj' := by
    intro p l
    refine Fin.lastCases ?_ (fun p => ?_) p <;> refine Fin.lastCases ?_ (fun l => ?_) l
    · simp
    · simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
      intro h
      exact (P.correction_away v l ⟨j,h⟩).elim
    · simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
      intro h
      exact (P.correction_away v p ⟨j,h.symm⟩).elim
    · simp only [Fin.lastCases_castSucc]
      exact fun h => congrArg Fin.castSucc ((P.correction v).injective h)

theorem source_last (v : Fin m) (j : Fin d) :
    P.source v j (Fin.last (b-s)) = P.selected v j := by
  change Fin.lastCases (motive := fun _ => Fin m) (P.selected v j) (P.correction v) (Fin.last (b-s)) = _
  rw [Fin.lastCases_last]

theorem source_other (v : Fin m) (j : Fin d) (i : Fin (b-s)) :
    P.source v j i.castSucc = P.correction v i := by
  change Fin.lastCases (motive := fun _ => Fin m) (P.selected v j) (P.correction v) i.castSucc = _
  rw [Fin.lastCases_castSucc]

def scale (v : Fin m) (j : Fin d) : Fin (b-s+1) → ℂ :=
  Fin.lastCases (polarity (kc:=kc) v (P.selected v j)) (P.correctionScale v j)

def charge (v : Fin m) (j : Fin d) : Charge S.motion (P.selectedColor v j) where
  i := P.D v
  m := b-s+1
  s := s
  j := P.D ∘ P.source v j
  u := P.U
  t := P.chosenPrice v j
  scale := P.scale v j
  ho := fun l => congrArg axis ((P.owner_eq (P.source v j l)).trans (P.owner_eq v).symm)
  hf := fun l => congrArg axis ((P.heir_eq (P.source v j l)).trans (P.heir_eq v).symm)
  hu := fun l => congrArg axis ((P.succ_eq l).trans (P.heir_eq v).symm)
  hc := by
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simp only [Function.comp_apply,P.source_last]
      exact fun _ => le_rfl
    simpa only [Function.comp_apply,P.source_other] using
      (P.correction_live v j i).1
  assigned := by
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · simpa only [Function.comp_apply,P.source_last,scale,Fin.lastCases_last]
        using P.chosen_live v j
    simpa only [Function.comp_apply,P.source_other,scale,Fin.lastCases_castSucc]
      using (P.correction_live v j i).2

/-- Safe corrections relative to any list of requested anchors included
among this evaluation and its d designated labels. -/
def pivot (v : Fin m) (j : Fin d) {n : ℕ} (A : Fin n ↪ Fin m) (i : Fin n)
    (h : P.selected v j = A i)
    (align : ∀ l, A l = v ∨ A l ∈ Set.range (P.selected v)) :
    Pivot A i (b-s) (b-s+1) where
  pick := P.source v j
  scale := P.scale v j
  chosen := Fin.last _
  at_i := by simpa only [P.source_last] using h
  unit := by simp only [scale,Fin.lastCases_last,polarity]; split <;> norm_num
  other := Fin.castSuccEmb
  safe := by
    intro u l eq
    have he : P.correction v u = A l := by simpa only [Fin.castSuccEmb_apply,P.source_other] using eq
    rcases align l with h | h
    · have hz := he.trans h
      simp only [Fin.castSuccEmb_apply,scale,Fin.lastCases_castSucc,correctionScale,hz,
        show ¬(kc ≤ v.val ∧ (P.selected v j).val < kc ∧ v.val < kc) from by omega,
        if_false]
    · exact (P.correction_away v u (he.symm ▸ h)).elim

#print axioms charge
#print axioms pivot
end OrderedPacket
end
end RectangularH3.Centered

namespace RectangularH3.Centered
open Packet
noncomputable section
variable {a r : ℕ} {L : Motion a r} {h g : Fin a}

def Charge.retarget (A : Charge L h) (eq : h = g) : Charge L g where
  i := A.i
  m := A.m
  s := A.s
  j := A.j
  u := A.u
  t := A.t
  scale := A.scale
  ho := A.ho
  hf := A.hf
  hu := A.hu
  hc := A.hc
  assigned := fun j => eq ▸ A.assigned j

namespace OrderedPacket
variable {b c m s kc q d n : ℕ} {S : Scheme a r}
    (P : OrderedPacket S b m s kc q d)
    (v : Fin m) (j : Fin d) (eq : P.selectedColor v j = g)
    (A : Fin n ↪ Fin m) (i : Fin n)
    (at_i : P.selected v j = A i)
    (align : ∀ l, A l = v ∨ A l ∈ Set.range (P.selected v))

include at_i align in
theorem corrected (R : Receiver S.motion b c g) (h : Fin R.p)
    (hr : R.packet h = (P.charge v j).retarget eq) :
    ∃ H : Correction R P.D P.U A i, H.h = h := by
  have goal : ∀ Q : Charge S.motion g,
      Q = (P.charge v j).retarget eq →
      ∃ (pivot : Pivot A i (b-s) Q.m) (up : Fin s → Fin Q.s),
        (∀ l, P.D (pivot.pick l) = Q.j l) ∧ pivot.scale = Q.scale ∧
        ∀ l, Q.u (up l) = P.U l := by
    intro Q he
    subst Q
    exact ⟨P.pivot v j A i at_i align,id,fun _ => rfl,rfl,fun _ => rfl⟩
  obtain ⟨p,u,hd,hs,hu⟩ := goal _ hr
  exact ⟨⟨h,p,hd,hs,u,hu⟩,rfl⟩

#print axioms corrected
end OrderedPacket
end
end RectangularH3.Centered
