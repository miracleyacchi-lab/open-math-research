import FourLift

namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness

def Between (b s d : ℕ) : Prop :=
  (3*d+1)*(s+1)+2 ≤ b ∧ b+3 ≤ (3*d+4)*(s-1)

theorem interval_arithmetic (b s r u k R J d x y : ℕ)
    (hs : 2 ≤ s) (h₁ : b=s+(u+R)) (h₂ : k+J=3*s)
    (h₃ : r=3*u+2*k) (h₄ : r=3*R+J)
    (hx : x<k) (hy : y<J) (hu : u=k*d+x) (hR : R=J*d+y)
    (hr : u*J ≤ k*R+r) (hbad : r<x*(J-y)) : Between b s d := by
  have hlo : 3*d+2 ≤ x := by
    by_contra! he
    have hle := Nat.mul_le_mul (show x≤3*d+1 by omega) (Nat.sub_le J y)
    have he' : (3*d+1)*J ≤ r := by rw [h₄,hR]; nlinarith
    exact (Nat.not_lt_of_ge (hle.trans he')) hbad
  have hhi : 3*d+6 ≤ J-y := by
    by_contra! he
    have hle := Nat.mul_le_mul_left x (show J-y≤3*d+5 by omega)
    have he' : x*(3*d+5) ≤ r := by
      rw [h₃,hu]
      nlinarith only [hx, Nat.mul_le_mul_right d hx.le]
    exact (Nat.not_lt_of_ge (hle.trans he')) hbad
  have hy' : 1 ≤ y := by
    by_contra! hy0
    have e : y=0 := by omega
    rw [e,Nat.sub_zero] at hbad
    rw [hu,hR,e] at hr
    nlinarith only [hr,hbad]
  have hb : b=(3*d+1)*s+(x+y) := by
    rw [h₁,hu,hR]
    nlinarith only [congrArg (fun z => z*d) h₂]
  unfold Between
  constructor
  · rw [Nat.mul_add,mul_one];omega
  · have he : (3*d+4)*(s-1)+(3*d+4)=(3*d+1)*s+3*s := by
      calc
        _ = (3*d+4)*(s-1+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)];ring
    omega

theorem only_between (b c : ℕ) (hb : 5 ≤ b) (hs : b+2 ≤ c)
    (hc : c<2*(b-1)) (ht : ¬Test b c) : ∃ d, Between b (c-b) d := by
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
  refine ⟨u/k, interval_arithmetic b (c-b) r u k R J _ (u%k) (R%J)
    (by omega) (by omega) (by omega) h₁ h₃ (Nat.mod_lt _ hk) (Nat.mod_lt _ hJ)
    ?_ ?_ hr hbad⟩
  · exact (Nat.div_add_mod _ _).symm
  · rw [he];exact (Nat.div_add_mod _ _).symm

theorem strip (b c j : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hl : (3*j+1)*(c-b-1) ≤ b+2) (hu : b ≤ (3*j+1)*(c-b+1)+1) :
    BoundedWitness b c (expected b c) := by
  by_cases ha : c=b+1
  · subst c
    exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  apply by_test b c hb (by omega) hc
  by_contra hn
  obtain ⟨d,hd,he⟩ := only_between b c hb (by omega) hc hn
  by_cases h : j≤d
  · have h' := Nat.mul_le_mul_right (c-b+1) (by omega : 3*j+1 ≤ 3*d+1)
    omega
  · have h' := Nat.mul_le_mul_right (c-b-1) (by omega : 3*d+4 ≤ 3*j+1)
    omega

def Residual : Prop := ∀ b c d : ℕ,13≤b → b+1<c → c<2*b-3 →
    2*b < 3*(c-b)*(c-b-1) → ¬Test b c → Between b (c-b) d →
    ComplexWitness b c (expected b c)

theorem exact_iff : H2Exact ↔ Residual := by
  constructor
  · intro h b c d hb hc hu _ _ _
    exact complex_of_bounded (h b c (by omega) (by omega) (by omega))
  · intro h
    apply BinaryExtension.exact_remaining
    intro b c hb hc hu hg ht
    obtain ⟨d,hd⟩ := only_between b c (by omega) (by omega) (by omega) ht
    exact h b c d hb hc hu hg ht hd
end ResearchVerification.Friedland.RectH2.GapBound
