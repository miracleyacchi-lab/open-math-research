import ParityDepth
import Sharper
namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness

theorem obstructions (b c : ℕ) (hb : 5 ≤ b) (hs : b+2 ≤ c)
    (hc : c<2*(b-1)) (ht : ¬Test b c) : ∃ d, Between b (c-b) d ∧ 4*d+5 ≤ c-b ∧ ((c-b)%2=0 → 6*d+6 ≤ c-b) := by
  let r:=expected b c
  let u:=2*b-r
  let k:=2*r-3*b
  let R:=r-c
  let J:=3*c-2*r
  have hp := global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧ r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧ _ at hp
  obtain ⟨_,hk,_,hJ,h₁,h₂,h₃,h₄,_⟩ := hp
  have he : u/k=R/J := by
    by_contra hn
    exact ht (.inl hn)
  have hbad : r < (u%k)*(J-R%J) := Nat.lt_of_not_ge fun h => ht (.inr (.inl h))
  have hr : u*J ≤ k*R+r := by
    have hn : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
    have eg : u*J+(b+c)*r=k*R+3*b*c := by
      rw [h₂,h₄]
      nlinarith only [congrArg (fun t => t*(2*R+J)) h₁,congrArg (fun t => t*(2*u+k)) h₃]
    nlinarith only [eg,hn]
  let d:=u/k
  let x:=u%k
  let y:=R%J
  have hx : x<k := Nat.mod_lt _ hk
  have hy : y<J := Nat.mod_lt _ hJ
  have hu : u=k*d+x := (Nat.div_add_mod _ _).symm
  have hr' : R=J*d+y := by unfold d y;rw [he];exact (Nat.div_add_mod _ _).symm
  have H := interval_arithmetic b (c-b) r u k R J d x y
    (by omega) (by omega) (by omega) h₁ h₃ hx hy hu hr' hr hbad
  refine ⟨d,H,?_⟩
  have hl : 3*d+2 ≤ x := by
    by_contra! hn
    have hle := Nat.mul_le_mul (show x≤3*d+1 by omega) (Nat.sub_le J y)
    have hr'' : (3*d+1)*J ≤ r := by rw [h₃,hr'];nlinarith
    exact (Nat.not_lt_of_ge (hle.trans hr'')) hbad
  apply depth_parity _ _ x y k J (J-y) r (depth _ _ _ (by omega) H).1
    (by omega) (by omega) _ _ hl _ hbad
  · rw [h₁,hu];ring
  · rw [h₃,hr'];ring
  · rw [hu,hr'] at hr
    nlinarith only [hr]


theorem obstruction_bound (b s d : ℕ) (h : Between b s d) (hd : 4*d+5 ≤ s) :
    4*b+12 ≤ (3*s+1)*(s-1) := by
  have hh := Nat.mul_le_mul_right (s-1) (by omega : 4*(3*d+4) ≤ 3*s+1)
  rw [Nat.mul_assoc] at hh
  have hb := h.2
  omega

theorem wide (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (h : (3*(c-b)+1)*(c-b-1)<4*b+12) :
    BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  apply by_test b c hb (by omega) hc
  by_contra hn
  obtain ⟨d,hd,hs',_⟩ := obstructions b c hb (by omega) hc hn
  exact Nat.not_lt_of_ge (obstruction_bound b (c-b) d hd hs') h

theorem even_obstruction (b s d : ℕ) (h : Between b s d) (hd : 6*d+6 ≤ s) :
    2*b+6 ≤ (s+2)*(s-1) := by
  have hh := Nat.mul_le_mul_right (s-1) (by omega : 2*(3*d+4) ≤ s+2)
  rw [Nat.mul_assoc] at hh
  have hb := h.2
  omega

theorem wide_even (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (he : (c-b)%2=0) (h : (c-b+2)*(c-b-1)<2*b+6) :
    BoundedWitness b c (expected b c) := by
  apply by_test b c hb (by omega) hc
  by_contra hn
  obtain ⟨d,hd,_,he'⟩ := obstructions b c hb (by omega) hc hn
  exact Nat.not_lt_of_ge (even_obstruction b (c-b) d hd (he' he)) h

def Left : Prop := ∀ b c d : ℕ,13≤b → b+1<c → c<2*b-3 →
    4*b+12 ≤ (3*(c-b)+1)*(c-b-1) → ¬Test b c → Between b (c-b) d →
    4*d+5 ≤ c-b → ((c-b)%2=0 → 6*d+6 ≤ c-b) → ComplexWitness b c (expected b c)

theorem iff_left : H2Exact ↔ Left := by
  constructor
  · intro h b c d hb hc hu _ _ _ _ _
    exact complex_of_bounded (h b c (by omega) (by omega) (by omega))
  · intro h
    apply BinaryExtension.exact_remaining
    intro b c hb hc hu _ ht
    obtain ⟨d,hd,hs,heven⟩ := obstructions b c (by omega) (by omega) (by omega) ht
    exact h b c d hb hc hu (obstruction_bound _ _ _ hd hs) ht hd hs heven
end ResearchVerification.Friedland.RectH2.GapBound
