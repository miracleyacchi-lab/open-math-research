import JointPaths

/-! The two-pole base pencil by itself suffices when its kernel fits into
the owner budget. Here we directly use the existing SlotData theorem.
No diagonal repair assumption enters this route. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module FourierPoles WeightedMoments ActualPathBlocks TriangularRightChart
  PoleCompression ActualGenericCompletion AlignedSingleProduct
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

def pairCoeffs (l : K → ℕ) : Fin 3 → Input l → Output l → ℂ :=
  ![fun g a => selector (low l) a g, fun g a => selector (high l) a g, 0]

omit [Fintype K] in
theorem two_base (l : K → ℕ) (s : I → ℕ) :
    powerSum (pairCoeffs l) (matShift (s:=s) 0) (selector (low s)) 0 = pathBase l s := by
  ext q p
  simp [powerSum,Fin.sum_univ_three,pairCoeffs,shift_selector,pathBase]

theorem pencil_slots (l : K → ℕ) (s : I → ℕ) (a g u d : ℕ)
    (ha : Fintype.card (Output l)=a) (hg : Fintype.card (Input l)=g)
    (hu : Fintype.card (Output s)=u) (hd : Fintype.card (Input s)=d)
    (hp : 0<g) (hbudget : a≤2*g)
    (hfit : (∑ k : K,∑ i : I,(s i-l k))≤4*u+d) : JointWitness.SlotData a g u d := by
  obtain ⟨H,⟨S,T,η,hs,hi,hn⟩,hr⟩ :=
    perturb_shift (pairCoeffs l) (matShift (s:=s) 0) (selector (low s)) 0
  rw [two_base] at hr
  let E := S * selector (low s)
  let R := spectralSum (pairCoeffs l) η E 0
  have h1 : (pathBase l s).rank ≤ R.rank :=
    hr.trans (spectral_rank _ H S T _ _ hs hi _)
  let eg := (Fintype.equivFinOfCardEq hg).symm
  let ea := (Fintype.equivFinOfCardEq ha).symm
  let eu := (Fintype.equivFinOfCardEq hu).symm
  let ed := (Fintype.equivFinOfCardEq hd).symm
  let L : Fin 2 → Matrix (Fin g) (Input (paths (Fin a) (Fin g))) ℂ :=
    fun i j h => Sum.elim (fun b => pairCoeffs l i.castSucc (eg j) (ea b)) (fun _ => 0) h.1
  let w := fun (b : Fin u) (i : Fin 2) => η (eu b) ^ i.val
  let M := fun (b : Fin u) (j : Fin d) => E (eu b) (ed j)
  let lam := fun i : Fin 2 => (i.val:ℂ)+1
  have hom : Function.Injective lam := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val:ℂ)+1=(j.val:ℂ)+1 from he)
  have hne (i) : lam i≠0 := by
    change (i.val:ℂ)+1 ≠ 0
    exact_mod_cast Nat.succ_ne_zero i.val
  apply scaled_slots (by decide) (by decide) hp (by omega) lam hom hne L w
    (fun b i => pow_ne_zero _ (hn _)) M
  have he : rectMatrix (fun i => blocks (L i))
      (fun i => Matrix.of fun j b => w b i * M b j) =
      R.submatrix (Equiv.prodCongr eg eu) (Equiv.prodCongr ea ed) := by
    ext ⟨j,b⟩ ⟨h,k⟩
    rw [Matrix.submatrix_apply]
    simp [R,rectMatrix,Fin.sum_univ_two,Fin.sum_univ_three,spectralSum,w,M,
      blocks,L,highInput,pairCoeffs,Fin.castSucc]
  rw [he,Matrix.rank_submatrix]
  have h2 := LinearMap.finrank_range_add_finrank_ker (pathBase l s).mulVecLin
  rw [← FourierMatching.rank_range,base_nullity,finrank_pi,Fintype.card_prod,ha,hd] at h2
  omega

#print axioms two_base
#print axioms pencil_slots
end
end ResearchVerification.Friedland.RectH2.Chain

namespace ResearchVerification.Friedland.RectH2.Chain
open Matrix Module FourierPoles WeightedMoments ActualPathBlocks TriangularRightChart
  PoleCompression ActualGenericCompletion AlignedSingleProduct
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 6500

def Budget (a g u d : ℕ) : Prop :=
  let k := a-g
  let j := u-d
  g/k=d/j → (k-g%k)*(d%j)≤4*u+d

theorem fit_sums {K I : Type} (a g u d : ℕ) (l : K → ℕ) (s : I → ℕ)
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (ha : Fintype.card (Output l)=a) (hg : Fintype.card (Input l)=g)
    (hu : Fintype.card (Output s)=u) (hd : Fintype.card (Input s)=d)
    (hcap : a*d ≤ g*u+(4*u+d)) (h : ∀ k i,l k ≤ s i) :
    (∑ k : K,∑ i : I,(s i-l k))≤4*u+d := by
  have hr := base_deficit l s
  have hz (k i) : l k - s i=0 := Nat.sub_eq_zero_of_le (h k i)
  simp only [hz,Finset.sum_const_zero,finrank_pi,Fintype.card_prod,hg,hu] at hr
  have hn := LinearMap.finrank_range_add_finrank_ker (pathBase l s).mulVecLin
  rw [base_nullity,finrank_pi,Fintype.card_prod,ha,hd] at hn
  omega

theorem slots_of_budget {a g u d : ℕ} (hp : 0<g) (ha : g<a) (hu : d<u)
    (hbudget : a≤2*g) (hcap : a*d ≤ g*u+(4*u+d)) (hh : Budget a g u d) :
    JointWitness.SlotData a g u d := by
  let k := a-g
  let j := u-d
  let t := g/k
  let v := d/j
  let x := g%k
  let z := d%j
  have hx : x<k := Nat.mod_lt _ (by unfold k;omega)
  have hz : z<j := Nat.mod_lt _ (by unfold j;omega)
  have ax : x+(k-x)=k := by omega
  have cz : z+(j-z)=j := by omega
  have ag : a=g+k := by omega
  have ud : u=d+j := by omega
  have eg : g=t*k+x := by rw [mul_comm];exact (Nat.div_add_mod g k).symm
  have ed : d=v*j+z := by rw [mul_comm];exact (Nat.div_add_mod d j).symm
  obtain ⟨hg',ha'⟩ := even_sizes x (k-x) t
  obtain ⟨hd',hu'⟩ := even_sizes z (j-z) v
  rw [ax,← eg] at hg' ha'
  rw [cz,← ed] at hd' hu'
  rw [← ag] at ha'
  rw [← ud] at hu'
  apply pencil_slots _ _ _ _ _ _ ha' hg' hu' hd' hp hbudget
  rcases lt_trichotomy t v with h|h|h
  · apply fit_sums a g u d _ _ ha' hg' hu' hd' hcap
    rintro (a|a) (b|b) <;> simp [highS] <;> omega
  · rw [h]
    have hh0 : (k-x)*z≤4*u+d := hh h
    simpa [Fintype.sum_sum_type,highS,Narrow] using hh0
  · have h0 (a : Narrow x (k-x)) (b : Narrow z (j-z)) :
        highS z (j-z) v b - highS x (k-x) t a = 0 := by
      cases a <;> cases b <;> simp [highS] <;> omega
    simp [h0]

open DenseSupportWitness OrderedPathWitness

def Direct (b c r : ℕ) : Prop :=
  5*b<3*r ∧ 4*r<7*b ∧ 3*r<4*c ∧ 5*c<4*r ∧ 12*b≤7*r ∧
    Budget (2*b-r) (3*r-5*b) (r-c) (4*c-3*r)

theorem direct_bound (b c : ℕ) (h : Direct b c (expected b c)) :
    BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  obtain ⟨hx,hy,hz,hw,hcut,gate⟩ := h
  have h₁ : r=5*a+2*g := by omega
  have h₂ : b=3*a+g := by omega
  have h₃ : r=4*u+d := by omega
  have h₄ : c=3*u+d := by omega
  have hcap : a*d ≤ g*u+r := by
    have he : (5*a+2*g)*(3*u+d)+(4*u+d)*(3*a+g)+a*d =
        3*(3*a+g)*(3*u+d)+g*u := by ring
    rw [← h₁,← h₂,← h₃,← h₄] at he
    have h : 3*b*c ≤ (b+c+1)*r := NarrowStrip.rank_budget b c
    nlinarith only [he,h]
  apply bounded_of_complex
  apply full_owner_witness
  apply JointWitness.of_slot_data a g u d b c r r le_rfl h₁ h₂ h₃ h₄
  exact slots_of_budget (a:=a) (g:=g) (u:=u) (d:=d) (by omega) (by omega)
    (by omega) (by omega) (h₃ ▸ hcap) gate

theorem example53 : BoundedWitness 53 72 91 := by
  apply direct_bound 53 72
  unfold Direct Budget
  dsimp only
  decide +kernel

theorem example64 : BoundedWitness 64 86 110 := by
  apply direct_bound 64 86
  unfold Direct Budget
  dsimp only
  decide +kernel

theorem example113 : BoundedWitness 113 155 196 := by
  apply direct_bound 113 155
  unfold Direct Budget
  dsimp only
  decide +kernel

def BeyondBudget : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
  let r := expected b c
  5*b<3*r → 4*r<7*b → 3*r<4*c → 5*c<4*r →
  r < (7*b-4*r)*(4*c-3*r) → ¬ Reversed b c r → ¬ splitTest b c →
  ¬ Direct b c r → BoundedWitness b c r

theorem beyond_iff : OutsideSplit ↔ BeyondBudget := by
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆ h₇ _
    exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆ h₇
    by_cases h : Direct b c r
    · exact direct_bound b c h
    exact H b c hb hs hc h₁ h₂ h₃ h₄ h₅ h₆ h₇ h

#print axioms slots_of_budget
#print axioms direct_bound
#print axioms example53
#print axioms example64
#print axioms example113
end
end ResearchVerification.Friedland.RectH2.Chain

namespace FriedlandIntegration
open ResearchVerification.Friedland.RectH2.Chain
open ResearchVerification.Friedland.SquareH2.Additional

theorem snapshotBudget :
    (OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 ∧
     OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2) ↔
    (small40 ∧ highTarget) ∧
     BeyondBudget ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  snapshot61.trans (and_congr Iff.rfl (and_congr beyond_iff Iff.rfl))

#print axioms snapshotBudget
end FriedlandIntegration
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierPoles
set_option maxHeartbeats 2200000

/-- An overflow of the two-pole kernel can only occur at equal secondary
quotients and two nonzero remainders. -/
theorem overflow {a g u d : ℕ} (ha : g<a) (hu : d<u)
    (hcap : a*d ≤ g*u+(4*u+d)) (h : ¬ Budget a g u d) :
    let k := a-g
    let j := u-d
    g/k=d/j ∧ 0<g%k ∧ 0<d%j ∧ 4*u+d<(k-g%k)*(d%j) := by
  intro k j
  have eq : g/k=d/j := by
    by_contra he
    exact h (fun ht => (he ht).elim)
  have hl : 4*u+d<(k-g%k)*(d%j) :=
    lt_of_not_ge (fun hle => h (fun _ => hle))
  have hd : 0<d%j := by
    by_contra! hh
    rw [show d%j=0 by omega,mul_zero] at hl
    omega
  refine ⟨eq,?_,hd,hl⟩
  by_contra! hh
  have e : g%k=0 := by omega
  rw [e,Nat.sub_zero] at hl
  have eg := Nat.div_add_mod g k
  rw [e,add_zero,eq] at eg
  have ed := Nat.div_add_mod d j
  have E : a*d = g*u+k*(d%j) := by
    calc
      a*d = (g+k)*d := by rw [show g+k=a by omega]
      _ = g*d + k*(j*(d/j)+d%j) := by rw [ed,add_mul]
      _ = g*d + (k*(d/j))*j + k*(d%j) := by ring
      _ = g*u + k*(d%j) := by rw [eg,← mul_add,show d+j=u by omega]
  omega

#print axioms overflow
end ResearchVerification.Friedland.RectH2.Chain
