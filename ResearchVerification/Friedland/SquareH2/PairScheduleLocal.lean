import ResearchVerification.Friedland.SquareH2.PairStructuredMinrank
import ResearchVerification.Friedland.SquareH2.PairKernelGroupAssembly

/-! Exact local two-plane detector for the original variable-slack
group schedule, with the original critical point count. The
total ambient rank-one gate is automatic at a>=8. For outgoing
groups the higher minrank gate is the original disjunction of
ambient total-pair or structured external-pair bounds.

This closes the local pair source interface without relying on
a separate exceptional common-factor incidence theorem. Global
label embeddings, three-plane overmark, finite schedule coverage,
and official H2 still require their own checked proofs. -/

namespace ResearchVerification.Friedland.SquareH2.PairScheduleLocal

open Matrix MvPolynomial PairOwnConormal PairLocalMinrank
open scoped BigOperators Classical

/-- Exact natural-number form of the carry bound. In the proof
the quantity N-2E is truncated at zero, as in the actual kernel
dimension, rather than treated as a signed dimension. -/
theorem deficit_bound (a m B k S₀ S₁ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hB : B ≤ m) (hk : k ≤ m)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)+S₁) :
    2*(m-k)*(m-k)+2*k*(m-k)+S₀-
      2*(SquareWidthAnchors.expected a m-B-k) ≤ 2*B+S₁ := by
  let r := SquareWidthAnchors.expected a m
  let u := m-k
  let E := r-B-k
  have hr := PartialNormalizedAmbient.expected_ge_three a m ha hm
  have hrle := (SquareGroupedArithmetic.rounding_bounds a m (by omega) hm).1
  change r ≤ m*m at hrle
  change 3*m ≤ r at hr
  have he : E+B+k=r := by dsimp [E]; omega
  have hu : u+k=m := Nat.sub_add_cancel hk
  have hv : m*m-r+r=m*m := Nat.sub_add_cancel hrle
  have hL : 2*m-2+2=2*m := by omega
  have hkm : k*(2*m-2)+2*k=2*k*m := by
    calc
      _ = k*(2*m-2+2) := by ring
      _ = _ := by rw [hL]; ring
  have hN : 2*u*u+2*k*u+2*k*m=2*m*m := by
    calc
      _ = 2*(u+k)*(u+k) := by rw [← hu]; ring
      _ = _ := by rw [hu]
  have hV : 2*(m*m-r)+2*r=2*m*m := by
    rw [← Nat.mul_add,hv,Nat.mul_assoc]
  change 2*(m*m-r)+S₀ ≤ k*(2*m-2)+S₁ at hcarry
  change 2*u*u+2*k*u+S₀-2*E ≤ 2*B+S₁
  omega

variable {I U E : Type} [Fintype I] [Fintype U] [Fintype E]

/-- The original minrank disjunction, using exactly the same
external variables for both alternatives. The incoming sparse
gate also rules out zero contractions of nonzero tensors. -/
theorem minrank_of_gate (t : I → ℂ) (Gin H : ℕ)
    (hH : 0 < H) (hm : H ≤ Fintype.card (Axis I U))
    (hin : ∀ g : Option I,Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hcarrier : (Fintype.card U+Gin)^2-Gin ≤ Fintype.card E)
    (hgate : H*(2*Fintype.card (Axis I U)-H) ≤ Fintype.card I+Fintype.card E ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card I →
        (Gin=1 → c=0) →
        x ≤ Fintype.card I-c → x ≤ Fintype.card U →
        y ≤ Fintype.card I-c → y ≤ Fintype.card U →
        z ≤ Fintype.card U-x → z ≤ Fintype.card U-y →
        StructuredMinrankCover.cost (Fintype.card I) (Fintype.card U)
          Gin c x y z ≤ Fintype.card E) :
    ∃ P : MvPolynomial (Points I U E) ℂ,P ≠ 0 ∧
      ∀ v : Points I U E → ℂ,eval v P ≠ 0 →
        ∀ F : Tensor I U,Conditions t F → Radial v F → F ≠ 0 →
          ∀ d : Fin 2 → ℂ,d ≠ 0 → H < (contraction F d).rank := by
  rcases hgate with ha|hs
  · have hsparse (g : Option I) :
        Nat.card (PairRankOneExclusion.Support (U:=U) t g) ≤ Fintype.card E := by
      rw [PairSupportCardinality.support_card]
      exact ((PairSupportCardinality.support_size_monotone
        (Fintype.card U)) (hin g)).trans hcarrier
    obtain ⟨P,hP,hgood⟩ := PairPartialAmbient.scalar_open (R:=E) t H hH hm ha
    obtain ⟨Q,hQ,hsparse⟩ := rank_one_open (R:=E) t hsparse
    refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
    intro v hv F hF hrad hn d hd
    rw [map_mul] at hv
    by_contra! hbad
    exact hn (hsparse v (right_ne_zero_of_mul hv) F hF hrad d hd
      (hgood v (left_ne_zero_of_mul hv) F hF hrad d hbad))
  · have hAxis : Nonempty (Axis I U) :=
      Fintype.card_pos_iff.mp (by omega)
    exact PairStructuredMinrank.minrank_open (R:=E) t Gin H hin hAxis hcarrier hs

/-- The exact local grouped schedule on the literal normalized
long coordinates. In addition to its given own slopes, it
constructs all actual external and outgoing factor pairs. -/
theorem grouped_detector {O : Type} [Fintype O]
    (a m k Gin G B S₀ S₁ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hk : k ≤ m) (hBm : B ≤ m)
    (t : Fin k → ℂ)
    (L : O → Type) [∀ r,Fintype (L r)]
    (d e : O → Fin 2 → ℂ)
    (hd : ∀ r,d r ≠ 0)
    (hde : ∀ r (mu : ℂ),(fun l => e r l-mu*d r l) ≠ 0)
    (hg : ∀ r,2 ≤ Fintype.card (L r))
    (hG : ∀ r,Fintype.card (L r) ≤ G)
    (hB : GroupedScheduleCapacity.outgoingCount (fun r => Fintype.card (L r))=B)
    (hS : GroupedScheduleCapacity.carry (fun r => Fintype.card (L r))=S₁)
    (hin : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hsame : Nat.card (Same t)=S₀)
    (hcarrier : (m-k+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-B-k)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)+S₁)
    (H : ℕ) (hH : 0 < H) (hHm : H ≤ m) (hneed : 2*G-1 ≤ H+1)
    (hgate : H*(2*m-H) ≤ SquareWidthAnchors.expected a m-B ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ k →
        (Gin=1 → c=0) →
        x ≤ k-c → x ≤ m-k →
        y ≤ k-c → y ≤ m-k →
        z ≤ m-k-x → z ≤ m-k-y →
        StructuredMinrankCover.cost k (m-k) Gin c x y z ≤
          SquareWidthAnchors.expected a m-B-k) :
    let E := SquareWidthAnchors.expected a m-B-k
    ∃ (v : Points (Fin k) (Fin (m-k)) (Fin E) → ℂ)
      (y z : ∀ r,L r → Axis (Fin k) (Fin (m-k)) → ℂ),
      ∀ F : Tensor (Fin k) (Fin (m-k)),Conditions t F → Radial v F →
        (∀ r,GroupChartCover.Incident
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (d r))
          (MultiRadialSelection.combination (fun l i j => F (l,i,j)) (e r))
          (y r) (z r)) → F=0 := by
  classical
  dsimp only
  let E := SquareWidthAnchors.expected a m-B-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin]
    omega
  have htotal := PartialNormalizedAmbient.total_pair_budget a m B k ha hm hBm hk
  have hcount : k+E=SquareWidthAnchors.expected a m-B := htotal.1
  have hbudget : 2*m-1 ≤ k+E := htotal.2
  have hd₀ := deficit_bound a m B k S₀ S₁ ha hm hBm hk hcarry
  have hG' : H ≤ Fintype.card (Axis (Fin k) (Fin (m-k))) := by
    rwa [hdim]
  have hgate' :
      H*(2*Fintype.card (Axis (Fin k) (Fin (m-k)))-H) ≤
        Fintype.card (Fin k)+Fintype.card (Fin E) ∨
      ∀ c x y z : ℕ,c+x+y+z ≤ H → c ≤ Fintype.card (Fin k) →
        (Gin=1 → c=0) →
        x ≤ Fintype.card (Fin k)-c → x ≤ Fintype.card (Fin (m-k)) →
        y ≤ Fintype.card (Fin k)-c → y ≤ Fintype.card (Fin (m-k)) →
        z ≤ Fintype.card (Fin (m-k))-x → z ≤ Fintype.card (Fin (m-k))-y →
        StructuredMinrankCover.cost (Fintype.card (Fin k))
          (Fintype.card (Fin (m-k))) Gin c x y z ≤ Fintype.card (Fin E) := by
    simpa only [hdim,Fintype.card_fin,hcount,E] using hgate
  obtain ⟨P,hP,hmin⟩ := minrank_of_gate (E:=Fin E) t Gin H hH hG' hin
    (by simpa only [Fintype.card_fin] using hcarrier) hgate'
  apply PairKernelGroupAssembly.local_detector t Gin L d e hd hde G B S₁
    hg hG hB hS
  · rw [hdim]
    omega
  · simpa only [hdim,Fintype.card_fin] using hbudget
  · exact hin
  · simpa only [Fintype.card_fin] using hcarrier
  · simpa only [Fintype.card_fin,hsame] using hd₀
  · refine ⟨P,hP,?_⟩
    intro v hv F hF hr hn d' hd'
    have hh := hmin v hv F hF hr hn d' hd'
    omega

/-- The final or other zero-carry pair block needs neither a
higher minrank gate nor any outgoing labels. -/
theorem terminal_of_schedule (a m k Gin S₀ : ℕ)
    (ha : 8 ≤ a) (hm : a ≤ m) (hk : k ≤ m)
    (t : Fin k → ℂ)
    (hin : ∀ g : Option (Fin k),Nat.card (PairSupportCardinality.Group t g) ≤ Gin)
    (hsame : Nat.card (Same t)=S₀)
    (hcarrier : (m-k+Gin)^2-Gin ≤ SquareWidthAnchors.expected a m-k)
    (hcarry : 2*(m*m-SquareWidthAnchors.expected a m)+S₀ ≤ k*(2*m-2)) :
    ∃ v : Points (Fin k) (Fin (m-k))
      (Fin (SquareWidthAnchors.expected a m-k)) → ℂ,
      ∀ F : Tensor (Fin k) (Fin (m-k)),Conditions t F → Radial v F → F=0 := by
  classical
  let E := SquareWidthAnchors.expected a m-k
  have hdim : Fintype.card (Axis (Fin k) (Fin (m-k)))=m := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin]
    omega
  have htotal := (PartialNormalizedAmbient.total_pair_budget a m 0 k ha hm
    (by omega) hk).2
  have htotal' : 2*m-1 ≤ k+E := by
    simpa only [Nat.sub_zero,E] using htotal
  have hd₀ := deficit_bound a m 0 k S₀ 0 ha hm (by omega) hk
    (by simpa only [add_zero] using hcarry)
  have hd : 2*(m-k)*(m-k)+2*k*(m-k)+S₀ ≤ 2*E := by
    simp only [Nat.sub_zero,mul_zero,add_zero] at hd₀
    omega
  apply PairKernelGroupAssembly.terminal_detector t Gin
  · rw [hdim]
    omega
  · simpa only [hdim,Fintype.card_fin] using htotal'
  · exact hin
  · simpa only [Fintype.card_fin] using hcarrier
  · simpa only [Fintype.card_fin,hsame] using hd

#print axioms terminal_of_schedule
#print axioms deficit_bound
#print axioms minrank_of_gate
#print axioms grouped_detector

end ResearchVerification.Friedland.SquareH2.PairScheduleLocal
