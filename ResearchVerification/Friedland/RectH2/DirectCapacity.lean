import ResearchVerification.Friedland.RectH2.BinaryDetector

/-! The original local path criterion also applies across a common
floor if the unrepaired residual already fits in the shared labels. -/
namespace ResearchVerification.Friedland.RectH2.DirectCapacity

open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector

theorem balanced_capacity (d a g B D b T q p : ℕ)
    (hpq : p ≤ q)
    (hq : q=3*((d+1)*a+d*g)+2*(a+g))
    (hb : b=2*((d+1)*a+d*g)+(a+g))
    (hp : p=3*((d+1)*B+d*D)+(B+D))
    (hT : T=2*((d+1)*B+d*D)+(B+D))
    (hfit : a*D ≤ p) :
    Witness b T q p := by
  let s := balanced d a g
  let t := balanced d B D
  have hq' : Fintype.card (Index s 1)=q := by
    simp only [s,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hq.symm
  have hp' : Fintype.card (Index t 0)=p := by
    simp only [t,index_card,balanced_sum,Fintype.card_sum,Fintype.card_fin,
      Nat.add_zero,one_mul]
    exact hp.symm
  have hb' : Fintype.card (Output s ⊕ Input s)=b := by
    rw [factor_card]
    simp only [s,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hb.symm
  have hT' : Fintype.card (Output t ⊕ Input t)=T := by
    rw [factor_card]
    simp only [t,balanced_sum,Fintype.card_sum,Fintype.card_fin]
    exact hT.symm
  apply LocalPathWitness.witness_of_paths s t b T q p hpq hq' hp' hb' hT'
  · intro i j
    have hi := (balanced_bounds d a g i).2
    have hj := (balanced_bounds d B D j).1
    change balanced d a g i - balanced d B D j ≤ 3*balanced d B D j+1
    omega
  · simpa [s,t,balanced,Fintype.sum_sum_type] using hfit

theorem equal_capacity (b c : ℕ) (hb : 5 ≤ b)
    (hs : b+2 ≤ c) (hc : c<2*(b-1)) :
    let r := expected b c
    let u := 2*b-r
    let k := 2*r-3*b
    let R := r-c
    let J := 3*c-2*r
    u/k=R/J → (u%k)*(J-R%J) ≤ r → BoundedWitness b c r := by
  dsimp only
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  let d := u/k
  let e := R/J
  let a := u%k
  let g := k-a
  let B := R%J
  let D := J-B
  intro heq hfit
  change d=e at heq
  change a*D ≤ r at hfit
  have hparams := global_path_parameters b c hb hs hc
  change 0<u ∧ 0<k ∧ 0<R ∧ 0<J ∧
    r=3*u+2*k ∧ b=2*u+k ∧ r=3*R+J ∧ c=2*R+J ∧
    u*J ≤ 2*R*k ∧ 0 ≤ slack b c r r at hparams
  obtain ⟨_,hk,_,hJ,hq0,hb0,hp0,hT0,_,_⟩ := hparams
  have hl := euclidean_balanced_counts u k hk
  change a+g=k ∧ (d+1)*a+d*g=u at hl
  have hr := euclidean_balanced_counts R J hJ
  change B+D=J ∧ (e+1)*B+e*D=R at hr
  have hq : r=3*((d+1)*a+d*g)+2*(a+g) := by
    rw [hl.1,hl.2]
    exact hq0
  have hb' : b=2*((d+1)*a+d*g)+(a+g) := by
    rw [hl.1,hl.2]
    exact hb0
  have hp : r=3*((e+1)*B+e*D)+(B+D) := by
    rw [hr.1,hr.2]
    exact hp0
  have hT : c=2*((e+1)*B+e*D)+(B+D) := by
    rw [hr.1,hr.2]
    exact hT0
  rw [← heq] at hp hT
  exact bounded_of_complex (full_owner_witness b c r
    (balanced_capacity d a g B D b c r r le_rfl hq hb' hp hT hfit))

theorem narrow_capacity (b T q p : ℕ) (h : NarrowChart b T q p)
    (hu : Unbalanced T p) (hfit : A b q * D T p ≤ (p:ℤ)) : Witness b T q p := by
  obtain ⟨hq,hb,hp,hT,_⟩ := signed_identities b T q p
  have hA : 0<A b q := h.left_pos
  have hG := h.positive_G
  have hB : 0<B T p := hu.1
  have hD := hu.2.2.1
  have hfit' : (A b q).toNat*(D T p).toNat ≤ p := by
    have he : ((A b q).toNat:ℤ)*(D T p).toNat ≤ (p:ℤ) := by
      rw [Int.toNat_of_nonneg hA.le,Int.toNat_of_nonneg hD.le]
      exact hfit
    exact_mod_cast he
  exact balanced_capacity 0 (A b q).toNat (G b q).toNat (B T p).toNat (D T p).toNat
    b T q p h.owners_le (by omega) (by omega) (by omega) (by omega) hfit'

def OverCapacity (b c : ℕ) : Prop :=
  let r := expected b c
  let u := 2*b-r
  let k := 2*r-3*b
  let R := r-c
  let J := 3*c-2*r
  r < (u%k)*(J-R%J)

theorem exact_of_repair_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
      ¬ DirectSimpleCase b c → EqualResidual b c → OverCapacity b c →
      ComplexWitness b c (expected b c))
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → (p:ℤ)<A b q*D T p → Witness b T q p) : H2Exact := by
  apply exact_of_equal_floor_gates
  · intro b c hb hs hc hstrip hn he
    by_cases ho : OverCapacity b c
    · exact outside b c hb hs hc hstrip hn he ho
    · exact complex_of_bounded
        (equal_capacity b c hb (by omega) hc he.1 (le_of_not_gt ho))
  · intro b T q p h hu
    rcases lt_or_ge (p:ℤ) (A b q*D T p) with ho|ho
    · exact unbalanced b T q p h hu ho
    · exact narrow_capacity b T q p h hu ho

#print axioms balanced_capacity
#print axioms equal_capacity
#print axioms narrow_capacity
#print axioms exact_of_repair_gates
end ResearchVerification.Friedland.RectH2.DirectCapacity
