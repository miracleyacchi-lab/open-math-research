import RectGeometry
namespace ResearchVerification.Friedland.RectH2.SelectedPole

open WeightedMoments LocalParameters PartialTangent DenseSupportWitness OrderedPathWitness
  BinaryDetector DirectCapacity

def cost (b T q p : ℕ) : ℕ :=
  let a := (A b q).toNat
  let g := (G b q).toNat
  let u := (B T p).toNat
  let d := (D T p).toNat
  a*d-min g a*min u d

theorem fits (b T q p : ℕ) (hpq : p≤q)
    (ha : 0 < A b q) (hg : 0 ≤ G b q) (hu : 0 ≤ B T p) (hd : 0 ≤ D T p)
    (h : cost b T q p ≤ p) : Witness b T q p := by
  obtain ⟨hq,hb,hp,hT,_⟩ := signed_identities b T q p
  exact binary_selected_witness (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat
    b T q p (by omega) hpq (by omega) (by omega) (by omega) (by omega) h

def Short (b c : ℕ) : Prop :=
  let r := expected b c
  2*b-r < 2*r-3*b ∧ r-c < 3*c-2*r

theorem direct (b c : ℕ) (hb : 5≤b) (hs : b+2≤c) (hc : c<2*(b-1))
    (h : Short b c) (hfit : cost b c (expected b c) (expected b c) ≤ expected b c) :
    BoundedWitness b c (expected b c) := by
  obtain ⟨hu,hk,hR,hJ,hq,hb',hp,hT,_,_⟩ := global_path_parameters b c hb hs hc
  unfold Short at h
  dsimp only at h
  apply bounded_of_complex
  apply full_owner_witness
  refine fits b c _ _ le_rfl ?_ ?_ ?_ ?_ hfit
  · unfold A leftU
    omega
  · unfold G leftK A leftU leftL
    omega
  · unfold B rightR
    omega
  · unfold D rightJ B rightV rightR
    omega

theorem local_fit (b T q p : ℕ) (h : NarrowChart b T q p) (hu : Unbalanced T p)
    (hfit : a0 b q*D T p ≤ (p:ℤ)) : Witness b T q p := by
  apply fits b T q p h.owners_le h.left_pos h.positive_G.le hu.1.le hu.2.2.1.le
  have hA : 0<A b q := h.left_pos
  have hG := h.positive_G
  have ha := h.positive_a0
  have hd := hu.2.2.1
  have hb : D T p < B T p := hu.2.2.2
  unfold a0 at ha hfit
  have hnat : ((A b q).toNat-(G b q).toNat)*(D T p).toNat ≤ p := by
    have hz : (((A b q).toNat-(G b q).toNat:ℕ):ℤ)=(A b q-G b q) := by omega
    have hle : (((A b q).toNat-(G b q).toNat:ℕ):ℤ)*(D T p).toNat ≤ (p:ℤ) := by
      rw [hz,Int.toNat_of_nonneg hd.le]
      exact hfit
    exact_mod_cast hle
  simp only [cost,min_eq_left (show (G b q).toNat ≤ (A b q).toNat by omega),
    min_eq_right (show (D T p).toNat ≤ (B T p).toNat by omega)]
  rwa [Nat.sub_mul] at hnat

theorem exact_of_product_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → EqualResidual b c → OverCapacity b c →
      (Short b c → expected b c < cost b c (expected b c) (expected b c)) →
      ComplexWitness b c (expected b c))
    (unbalanced : ∀ b T q p : ℕ, NarrowChart b T q p →
       Unbalanced T p → (p:ℤ)<a0 b q*D T p → Witness b T q p) : H2Exact := by
  apply exact_of_repair_gates
  · intro b c hb hs hc hstrip hn he ho
    by_cases h : Short b c
    · rcases lt_or_ge (expected b c) (cost b c (expected b c) (expected b c)) with hl|hl
      · exact outside b c hb hs hc hstrip hn he ho (fun _ => hl)
      · exact complex_of_bounded (direct b c hb (by omega) hc h hl)
    · exact outside b c hb hs hc hstrip hn he ho (fun hh => (h hh).elim)
  · intro b T q p h hu _
    rcases lt_or_ge (p:ℤ) (a0 b q*D T p) with hl|hl
    · exact unbalanced b T q p h hu hl
    · exact local_fit b T q p h hu hl

end ResearchVerification.Friedland.RectH2.SelectedPole

#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.direct
#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.local_fit
#print axioms ResearchVerification.Friedland.RectH2.SelectedPole.exact_of_product_gates
