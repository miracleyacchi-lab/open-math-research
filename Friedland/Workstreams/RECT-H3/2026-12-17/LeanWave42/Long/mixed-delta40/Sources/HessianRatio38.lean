import TightFour38
import HighWidth37

/-! Exact translation of an outside-effect budget into a strict
fraction of the contact dimensions. No numerical search. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r t E H M q w δ : ℕ}

theorem ceil_scale38 (hs : Strict a b c) (hle : deficit a b c < (q+1)*L a b) :
    expected a b c ≤ c*(q+1) := by
  have ht : 0<L a b := by have := hs.first;unfold L;omega
  apply Nat.le_of_lt_succ
  suffices hh : expected a b c * L a b < (c*(q+1)+1)*L a b from Nat.lt_of_mul_lt_mul_right hh
  have h₀ := Nat.mul_le_mul_right c (show deficit a b c+1 ≤ (q+1)*L a b by omega)
  linarith only [h₀,slack34 hs,ht]

theorem cross_height38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    q*M≤H ∨ (27*L a b ≤ 62*M ∧ 23*(q*M) ≤ 27*H) := by
  obtain ⟨ha,hb,_⟩ := tight_pair38 hs hc hq hlo
  have hqa : q≤a := by omega
  have hab := hs.ordered₁
  have hcost : q*(L a b+1-q)≤deficit a b c :=
    (Nat.mul_le_mul_left q (show L a b+1-q ≤ L a b by omega)).trans hlo
  by_cases hs' : q+M ≤ b
  · exact Or.inl (local_lower34 hs hu hqa hs' hcost)
  right
  have hM : 27*q≤4*M := by omega
  refine ⟨by unfold L;omega,?_⟩
  obtain ⟨u,hus,_,_,hg⟩ := hu
  have hr := (hqa.trans hs.ordered₁).trans (hs.ordered₂.trans (strict_labels28 hs)).le
  let e := Fin.castLEEmb hr
  have hx := batch_preimage34 (word_family31 u hus) hs hqa
    (show q+0≤b by omega) e (hg.mono fun _ _ _ => Nat.zero_le _)
  obtain ⟨z,⟨hz,hi⟩,hh⟩ := ((hg.and (lift_open28 (radial_independent28
    (expected_pos_lt_product hs).2.le))).and hx).nonempty
  have hw (i) : finrank ℂ ((tangentQ31 z i).map (wordSpanQ31 u z).mkQ) = L a b-M :=
    (quotient_twice31 (radialSpan28 z) (wordSpace31 u z) _ le_sup_left).trans (hz.2.2 i)
  have h₁ := hh.1.trans (local_cross34 z e hi (wordSpanQ31 u z) (wordSpanQ31 u z)
    le_rfl (fun _ => inf_le_right) hw)
  rw [(pair_ranks34 u z hi hz.1).1,min_eq_right hcost] at h₁
  have hs₁ := h.2.2.2.2.1
  have h₂ : q*(L a b+1-q)+q*q=q*L a b+q := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by unfold L;omega),Nat.mul_add,Nat.mul_one]
  have h₃ : q*(L a b-M)+q*M=q*L a b := by rw [← Nat.mul_add,Nat.sub_add_cancel hs₁]
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_left q hM,Nat.zero_le q]

theorem fraction_budget38 (hq : 16≤q) (hc : 3*t≤c) (hm : M+w=t)
    (hr : r≤c*(q+1)) (hH : q*M≤H ∨ (27*t ≤ 62*M ∧ 23*(q*M) ≤ 27*H))
    (hu : δ+c*H<r*M+H*w) : 5*δ < 2*((r-H)*M) := by
  have h₁ := Nat.mul_le_mul_right M hr
  have h₂ := Nat.mul_le_mul_left c (Nat.mul_le_mul_right M hq)
  have h₃ := Nat.mul_le_mul_right H hc
  have h₄ := congrArg (fun x : ℕ => x*H) hm
  have h₅ := Nat.mul_le_mul_right M (show r≤r-H+H by omega)
  rcases hH with h|⟨h,h'⟩
  · have h₆ := Nat.mul_le_mul_left c h
    linarith only [hu,h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (c*H),Nat.zero_le (M*H)]
  · have h₆ := Nat.mul_le_mul_right H h
    have h₇ := Nat.mul_le_mul_left c h'
    linarith only [hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇,Nat.zero_le (c*H)]

theorem negative_height38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (hneg : deficit a b c ≤ (q+1)*(L a b+1-(q+1)))
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    q*M≤H ∨ (3*(L a b-M) ≤ 4*M ∧ q*M ≤ H+(L a b-M)) := by
  obtain ⟨ha,hb,_⟩ := tight_pair38 hs hc hq hlo
  have hqa : q+1≤a := by omega
  have hab := hs.ordered₁
  have hcost : q*(L a b+1-q)≤deficit a b c :=
    (Nat.mul_le_mul_left q (show L a b+1-q ≤ L a b by omega)).trans hlo
  by_cases hs' : q+M ≤ b
  · exact Or.inl (local_lower34 hs hu (by omega) hs' hcost)
  right
  refine ⟨by unfold L;omega,?_⟩
  have hroom : 2*(a+b)<expected a b c := by
    apply lt_trans _ (strict_labels28 hs)
    unfold L at hc
    omega
  obtain ⟨s,hs₁,_,hs₃⟩ := actual_double35 hs hu hqa hneg hroom
  have hs₄ : deficit a b c-H ≤ (q+1)*(L a b-M) := by
    by_cases hs₀ : s=0
    · rw [hs₀,Nat.zero_mul] at hs₃
      omega
    exact hs₃.trans (Nat.mul_le_mul hs₁ (by omega))
  have h₁ := h.2.2.2.2.1
  have h₂ : q*(L a b-M)+q*M=q*L a b := by rw [← Nat.mul_add,Nat.sub_add_cancel h₁]
  linarith only [hlo,hs₄,h₂,show deficit a b c ≤ deficit a b c-H+H by omega]

theorem negative_fraction38 (hq : 16≤q) (hc : 3*t≤c) (hm : M+w=t)
    (hr : r≤c*(q+1)) (hH : q*M≤H ∨ (3*w ≤ 4*M ∧ q*M ≤ H+w))
    (hu : δ+c*H<r*M+H*w) : 8*δ < 3*((r-H)*M) := by
  have h₁ := Nat.mul_le_mul_right M hr
  have h₂ := Nat.mul_le_mul_left c (Nat.mul_le_mul_right M hq)
  have h₃ := Nat.mul_le_mul_right H hc
  have h₄ := congrArg (fun x : ℕ => x*H) hm
  have h₅ := Nat.mul_le_mul_right M (show r≤r-H+H by omega)
  rcases hH with h|⟨h,h'⟩
  · have h₆ := Nat.mul_le_mul_left c h
    linarith only [hu,h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (c*H),Nat.zero_le (M*H)]
  · have h₆ := Nat.mul_le_mul_right H h
    have h₇ := Nat.mul_le_mul_left c h'
    have h₈ := Nat.mul_le_mul_left c h
    linarith only [hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,Nat.zero_le (c*H)]

#print axioms ceil_scale38
#print axioms cross_height38
#print axioms fraction_budget38
#print axioms negative_height38
#print axioms negative_fraction38
end
end RectangularH3.FortyEight
