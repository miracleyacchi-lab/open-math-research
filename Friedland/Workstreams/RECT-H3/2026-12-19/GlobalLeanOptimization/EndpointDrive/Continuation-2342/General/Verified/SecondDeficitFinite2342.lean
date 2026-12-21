import SecondDeficitBounds2342

namespace RectangularH3.Backwards107

private def secondEnd2342 (a b : ℕ) : ℕ :=
  min (Upper a b-1) (((a*b-(L a b+2))*L a b)/(L a b+2))

private theorem p30_second_right_end2342 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterOddPencil2320 a b c) (he : deficit a b c = L a b+2) :
    c=secondEnd2342 a b := by
  have hr := expected_pos_lt_product hs
  have hR : expected a b c = a*b-(L a b+2) := by unfold deficit at he; omega
  have he0 : 0<deficit a b c := by omega
  have hden : c≤expected a b c*L a b/deficit a b c := by
    apply (Nat.le_div_iff_mul_le he0).mpr
    rw [Nat.mul_comm]
    exact (strict_slack_nonnegative_2320 hs).2
  have hu : c≤Upper a b-1 := by have := hs.upper; omega
  by_cases hi : c+1<Upper a b
  · have hlt := p28_interior_end_slack_lt_2320 hs hp.1.1 hi
    have hx : expected a b c*L a b/deficit a b c ≤ c := by
      by_contra! hn
      have hq : c+1≤expected a b c*L a b/deficit a b c := by omega
      have hm := (Nat.le_div_iff_mul_le he0).mp hq
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm c] at hm
      omega
    unfold secondEnd2342
    rw [←hR,←he,show expected a b c*L a b/deficit a b c=c by omega,min_eq_right hu]
  · unfold secondEnd2342
    rw [←hR,←he,show Upper a b-1=c by omega,min_eq_left hden]

private def secondCandidate2342 (a b c : ℕ) : Prop :=
    (a,b,c)=(4,5,8) ∨ (a,b,c)=(4,11,25) ∨
    (a,b,c)=(4,25,66) ∨ (a,b,c)=(4,27,72) ∨ (a,b,c)=(6,11,43)

private def secondFiniteCheck2342 (a b : ℕ) : Prop :=
  let c := secondEnd2342 a b
  a≤b → b<c → c<Upper a b → deficit a b c = L a b+2 →
  ¬smallSecondActualHit2320 a b c → ¬oddSecondActualHit2258 a b c →
  ¬ShortPencil.Wide.Certified a b c →
  secondCandidate2342 a b c

private instance (a b : ℕ) : Decidable (secondFiniteCheck2342 a b) := by
  unfold secondFiniteCheck2342 smallSecondActualHit2320 oddSecondActualHit2258 secondCandidate2342
  infer_instance

private theorem table4_2342 : ∀ b : Fin 121, secondFiniteCheck2342 4 b := by decide +kernel
private theorem table5_2342 : ∀ b : Fin 121, secondFiniteCheck2342 5 b := by decide +kernel
private theorem table6_2342 : ∀ b : Fin 121, secondFiniteCheck2342 6 b := by decide +kernel
private theorem table7_2342 : ∀ b : Fin 121, secondFiniteCheck2342 7 b := by decide +kernel
private theorem table8_2342 : ∀ b : Fin 121, secondFiniteCheck2342 8 b := by decide +kernel

theorem p30_second_five_candidates_2342 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterOddPencil2320 a b c) (he : deficit a b c=L a b+2) :
    (a,b,c)=(4,5,8) ∨ (a,b,c)=(4,11,25) ∨
    (a,b,c)=(4,25,66) ∨ (a,b,c)=(4,27,72) ∨ (a,b,c)=(6,11,43) := by
  obtain ⟨ha,hb⟩ := p30_second_bounded_2342 hs hp he
  have h4 := hs.first
  have h120 : b<121 := by
    have hcases : a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl <;> norm_num at hb <;> omega
  let i : Fin 121 := ⟨b,h120⟩
  have ht : secondFiniteCheck2342 a b := by
    have hcases : a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl
    · exact table4_2342 i
    · exact table5_2342 i
    · exact table6_2342 i
    · exact table7_2342 i
    · exact table8_2342 i
  have hc := p30_second_right_end2342 hs hp he
  unfold secondFiniteCheck2342 at ht
  rw [←hc] at ht
  refine ht hs.ordered₁ hs.ordered₂ hs.upper he hp.1.2.2
    (fun ho => hp.1.1.1.2.2 (Or.inl ho)) ?_
  intro hPencil
  have hCut : allPencilSpareHit0243 a b c := Or.inl hPencil
  repeat' first | exact hp.2.2 hCut | replace hp := hp.1

#print axioms p30_second_five_candidates_2342
end RectangularH3.Backwards107
