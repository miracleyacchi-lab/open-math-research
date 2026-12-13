import TwinResult

namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness

set_option maxHeartbeats 1500000 in
theorem lower_depth (b s d x y k J r : ℕ)
    (hd : 1 ≤ d) (hs : 4*d+5 ≤ s) (hb : b=(3*d+1)*s+(x+y))
    (ht : k+J=3*s) (h₁ : r=3*x+(3*d+2)*k) (h₂ : r=3*y+(3*d+1)*J)
    (hx : 3*d+2 ≤ x) (hy : 1 ≤ y)
    (hfit : x*J ≤ k*y+r) (hbad : r<x*(J-y)) :
    12*d*d+22*d+11 ≤ b := by
  by_cases h : 4*d+6 ≤ s
  · nlinarith only [hb,hd,hx,hy,Nat.mul_le_mul_left (3*d+1) h]
  have hs' : s=4*d+5 := by omega
  have hsum : k+J=12*d+15 := by omega
  have hid : x+(2*d+1)*k=y+3*d+(2*d+1)*(6*d+5) := by
    nlinarith only [h₁,h₂,hsum,congrArg (fun z => d*z) hsum]
  have hk : 6*d+5 ≤ k := by
    by_contra! hn
    have hu : y+5*d+1 ≤ x := by
      nlinarith only [hid,Nat.mul_le_mul_left (2*d+1) (show k≤6*d+4 by omega)]
    have hp := Nat.mul_le_mul_right J hu
    have hq := Nat.mul_le_mul_right y (show k+3≤J by omega)
    nlinarith only [hfit,h₂,hp,hq,Nat.mul_le_mul hd (show 1≤J by omega)]
  have hxy : 3*d+6 ≤ x+y := by
    by_cases he : k=6*d+5
    · rw [he] at hid
      have hxy' : x=y+3*d := by omega
      have hj : J=6*d+10 := by omega
      by_contra! hw
      have he' : y=2 := by omega
      have hh : J-y=6*d+8 := by omega
      rw [hh] at hbad
      rw [hj,he'] at h₂
      rw [show x=3*d+2 by omega] at hbad
      nlinarith only [h₂,hbad]
    · have hq := Nat.mul_le_mul_left (2*d+1) (show 6*d+6 ≤ k by omega)
      nlinarith only [hid,hq,hx,hd]
  rw [hs'] at hb
  nlinarith only [hb,hxy]

set_option maxHeartbeats 2000000 in
theorem cutoff (b c : ℕ) (hb : 5 ≤ b) (hs : b+2 ≤ c)
    (hc : c<2*(b-1)) (ht : ¬Test b c) :
    let r:=expected b c
    let d:=(2*b-r)/(2*r-3*b)
    1 ≤ d → 12*d*d+22*d+11 ≤ b := by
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
  change 1 ≤ d → 12*d*d+22*d+11 ≤ b
  intro hd
  have hl : 3*d+2 ≤ x := by
    by_contra! hn
    have hle := Nat.mul_le_mul (show x≤3*d+1 by omega) (Nat.sub_le J y)
    have hr'' : (3*d+1)*J ≤ r := by rw [h₃,hr'];nlinarith
    exact (Nat.not_lt_of_ge (hle.trans hr'')) hbad
  have hy' : 1 ≤ y := by
    by_contra! hy0
    have e : y=0 := by omega
    change r<x*(J-y) at hbad
    rw [e,Nat.sub_zero] at hbad
    rw [hu,hr',e] at hr
    nlinarith only [hr,hbad]
  have hs' : k+J=3*(c-b) := by omega
  have hb' : b=(3*d+1)*(c-b)+(x+y) := by
    have hu' : b=c-b+(u+R) := by omega
    conv_lhs => rw [hu',hu,hr']
    nlinarith only [congrArg (fun t => d*t) hs']
  have he₁ : r=3*x+(3*d+2)*k := by rw [h₁,hu];ring
  have he₂ : r=3*y+(3*d+1)*J := by rw [h₃,hr'];ring
  have hfit : x*J ≤ k*y+r := by
    rw [hu,hr'] at hr
    nlinarith only [hr]
  have he : 4*d+5≤c-b := (depth_parity _ _ x y k J (J-y) r (depth _ _ _ (by omega) H).1
    hs' (show y+(J-y)=J by omega) he₁ he₂ hl hfit hbad).1
  exact lower_depth b (c-b) d x y k J r hd he hb' hs' he₁ he₂ hl hy' hfit hbad

theorem early (b c : ℕ) (hb : 5 ≤ b) (hs : b+2≤c) (hc : c<2*(b-1))
    (h : let r:=expected b c
         let d:=(2*b-r)/(2*r-3*b)
         1 ≤ d ∧ b<12*d*d+22*d+11) : BoundedWitness b c (expected b c) := by
  apply by_test _ _ hb hs hc
  by_contra hn
  exact Nat.not_lt_of_ge (cutoff b c hb hs hc hn h.1) h.2

theorem positive44 (b c : ℕ) (hb : 5 ≤ b) (hs : b+2≤c) (hc : c<2*(b-1))
    (hp : 0<(2*b-expected b c)/(2*expected b c-3*b)) (hu : b≤44) :
    BoundedWitness b c (expected b c) := by
  apply early _ _ hb hs hc
  refine ⟨hp,?_⟩
  let d:=(2*b-expected b c)/(2*expected b c-3*b)
  change 0<d at hp
  change b<12*d*d+22*d+11
  nlinarith

#print axioms lower_depth
#print axioms cutoff
#print axioms early
#print axioms positive44
#check positive44

open scoped Nat
def firstB (d : ℕ) := 12*d*d+22*d+11
def firstC (d : ℕ) := 12*d*d+26*d+16
def firstR (d : ℕ) := 18*d*d+36*d+19

theorem first_expected (d : ℕ) :
    expected (firstB d) (firstC d)=firstR d := by
  rw [expected_eq]
  have hp : 0 < firstB d+firstC d+1 := by omega
  have ht : (firstB d+firstC d+1)*firstR d=3*firstB d*firstC d+(6*d+4) := by
    unfold firstB firstC firstR
    ring
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hp).mpr
    omega
  · by_contra! hn
    have h₁ := (ceilDiv_le_iff_le_mul hp).mp
      (le_refl (3*firstB d*firstC d ⌈/⌉ (firstB d+firstC d+1)))
    have h₂ := Nat.mul_le_mul_left (firstB d+firstC d+1)
      (show 3*firstB d*firstC d ⌈/⌉ (firstB d+firstC d+1)+1 ≤ firstR d from hn)
    rw [Nat.mul_add,mul_one] at h₂
    have hl : 6*d+4 < firstB d+firstC d+1 := by
      unfold firstB firstC
      omega
    omega

set_option maxHeartbeats 1400000 in
theorem attains (d : ℕ) (hd : 1 ≤ d) :
    5≤firstB d ∧ firstB d+2≤firstC d ∧ firstC d<2*(firstB d-1) ∧
    (2*firstB d-expected (firstB d) (firstC d))/(2*expected (firstB d) (firstC d)-3*firstB d)=d ∧
    ¬Test (firstB d) (firstC d) := by
  have hk : 2*firstR d-3*firstB d=6*d+5 := by
    unfold firstR firstB
    apply Nat.sub_eq_of_eq_add
    ring
  have hj : 3*firstC d-2*firstR d=6*d+10 := by
    unfold firstR firstC
    apply Nat.sub_eq_of_eq_add
    ring
  have hu : 2*firstB d-firstR d=(3*d+3)+(6*d+5)*d := by
    unfold firstR firstB
    apply Nat.sub_eq_of_eq_add
    ring
  have hv : firstR d-firstC d=3+(6*d+10)*d := by
    unfold firstR firstC
    apply Nat.sub_eq_of_eq_add
    ring
  have hle : 3*d+3<6*d+5 := by omega
  have hre : 3<6*d+10 := by omega
  have hp : 0<6*d+5 := by omega
  have hq : 0<6*d+10 := by omega
  have hdiv : (2*firstB d-firstR d)/(2*firstR d-3*firstB d)=d := by
    rw [hu,hk,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hle,zero_add]
  rw [first_expected]
  refine ⟨?_,?_,?_,hdiv,?_⟩
  · unfold firstB; omega
  · unfold firstB firstC; omega
  · unfold firstB firstC; omega
  · unfold Test
    dsimp only
    rw [first_expected,hdiv,hk,hj,hu,hv,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hre,
      zero_add,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hle,Nat.mod_eq_of_lt hre]
    rintro (hne|hle'|⟨⟨hlt,_⟩,_⟩)
    · exact hne rfl
    · rw [show 6*d+10-3=6*d+7 by omega] at hle'
      unfold firstR at hle'
      nlinarith
    · have hh := Nat.mul_le_mul_left (6*d+5) hd
      omega

#print axioms first_expected
#print axioms attains
#check attains
end ResearchVerification.Friedland.RectH2.GapBound

namespace ResearchVerification.Friedland.RectH2.GapBound
open OrderedPathWitness

def Slice (p : ℕ → Prop) : Prop := ∀ b c : ℕ, 5 ≤ b → b<c → c<2*(b-1) →
  let r:=expected b c
  let u:=2*b-r
  let k:=2*r-3*b
  let v:=r-c
  let j:=3*c-2*r
  (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ p (u/k)) → BoundedWitness b c r

def Residue (p : ℕ → Prop) : Prop := ∀ b c : ℕ, 34 ≤ b → b+1<c → c<2*(b-1) →
  let r:=expected b c
  let u:=2*b-r
  let k:=2*r-3*b
  let v:=r-c
  let j:=3*c-2*r
  u/k=v/j → r<(u%k)*(j-v%j) → p (u/k) →
  (0<u/k → firstB (u/k) ≤ b) → (42 ≤ b ∨ VariableWidth.Hard b c) →
  ¬VariableWidth.Covered b c → ¬TwinWidth.Test b c → BoundedWitness b c r

theorem slice_iff (p : ℕ → Prop) : Slice p ↔ Residue p := by
  unfold Slice Residue
  dsimp only
  constructor
  · intro h b c hb hs hc he ht hp _ _ _ _
    exact h b c (by omega) (by omega) hc ⟨hs,he,ht,hp⟩
  · intro h b c hb hs hc hq
    obtain ⟨hs',he,ht,hp⟩ := hq
    by_cases hl : b≤33
    · exact VariableWidth.to33 b c hb hs hc hl
    by_cases hi : 42 ≤ b ∨ VariableWidth.Hard b c
    · by_cases hk : VariableWidth.Covered b c
      · apply RectOfficial.covered _ _ hb hs hc
        exact .inr (.inr (.inr (.inr hk)))
      by_cases hw : TwinWidth.Test b c
      · exact TwinWidth.by_test _ _ hw
      have hbad : ¬Test b c := fun hh => hk (.inl hh)
      exact h b c (by omega) hs' hc he ht hp (cutoff b c hb (by omega) hc hbad) hi hk hw
    · exact VariableWidth.through41 b c hb hs hc (by omega) (fun hh => hi (.inr hh))
#print axioms slice_iff
#check slice_iff
end ResearchVerification.Friedland.RectH2.GapBound
