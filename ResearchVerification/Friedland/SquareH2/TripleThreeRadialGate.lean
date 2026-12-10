import ResearchVerification.Friedland.SquareH2.NormalizedAmbientMinrank
import ResearchVerification.Friedland.TripleLowRankCover
import ResearchVerification.Friedland.MultiRadialIncidence
import ResearchVerification.Friedland.TripleTwoRadialGate

/-! The three-equation branch of the original square H2 triple
rank gate, counting the m own diagonal equations in the scalar
ambient gate. On a common nonempty open of the E actual external
pairs, the normalized nonzero conormal is first concise, and all
nonzero contractions have rank >=3 if m+E >= 4*m-4.
The finite projective low-rank cover is then excluded using the
three-equation incidence bound D <= 3*E. -/

namespace ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate

open TripleOwnConormal TripleDirectionCharts TripleMinrankOpen
open TripleSecantGeometry TripleUnmarkedCharts
open TripleLowRankCover MultiRadialPairCharts MvPolynomial
open scoped BigOperators

variable {m E H : ℕ}

/-- The actual fixed own diagonal equations survive contraction. -/
theorem contraction_diagonal (s t : Fin m → ℂ) (F : Tensor (Fin m))
    (hf : Conditions s t F) (a : Vec) (i : Fin m) :
    contraction F a i i=0 := by
  simp [contraction,hf.1]

/-- The total-pair ambient gate and the finite lost-support detector
hold on the same tuple. No extra m radial pairs are spent. -/
theorem ambient_rank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (H : ℕ) (hH : 0 < H) (hHm : H ≤ m)
    (hbudget : H*(2*m-H) ≤ m+E) (hE : 2*(m-1) ≤ E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hamb⟩ := NormalizedAmbientMinrank.normalized_open
    (m:=m) (E:=E) H hH hHm hbudget
  obtain ⟨B,hB,hsparse⟩ := SparseRadialExclusion.simultaneous_sparse_open
    (J:=Fin m) (C:=Fin m) (R:=Fin E)
  refine ⟨A*B,mul_ne_zero hA hB,?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  by_contra! hr
  have hzero : contraction F x=0 :=
    hamb v ha (contraction F x) hr
      (contraction_diagonal s t F hF x) (contraction_radial v F hrad x)
  have hcard : (lostCells s t x).card≤Fintype.card (Fin E) := by
    rw [Fintype.card_fin]
    exact (TripleFirstConcise.lost_bound s t hg hm x hx).trans hE
  have hz (l : Fin 3) : (fun p : Fin m × Fin m => F (l,p.1,p.2))=0 := by
    apply hsparse v hb (lostCells s t x) _ hcard
    · intro p hp
      exact TripleFirstConcise.slice_zero_outside s t hg.1 F hF x hzero l p.1 p.2 hp
    · intro r
      rw [Fintype.sum_prod_type]
      exact hrad r l
  apply hn
  funext q
  obtain ⟨l,i,j⟩ := q
  exact congrFun (hz l) (i,j)

/-- The exact ambient total-pair rank-two exclusion implies the
intrinsic three-plane minrank required by multi-equation incidence. -/
theorem three_minrank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hE : 4*m-4 ≤ m+E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank := by
  obtain ⟨Q,hQ,hgood⟩ := ambient_rank_open (E:=E) s t hg hm 2
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨Q,hQ,?_⟩
  intro v hv F hf hr hn x hx
  exact hgood v hv F hf hr hn x hx

/-- Nonzero projective rescaling preserves the intrinsic minrank
of all three actual slices, using the transpose convention in
MultiRadialSelection.combination. -/
theorem three_intrinsic (F : Tensor (Fin m)) (c : ℂ) (hc : c≠0)
    (hf : ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (fun l : Fin 3 => fun i j => c*F (l,i,j)) := by
  intro a ha
  have he : MultiRadialSelection.combination
      (fun l : Fin 3 => fun i j => c*F (l,i,j)) a =
        c • (contraction F a).transpose := by
    ext j i
    change (∑ l : Fin 3,a l*(c*F (l,i,j)))=
      c*(∑ l : Fin 3,a l*F (l,i,j))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc),Matrix.rank_transpose]
  exact hf a ha

noncomputable def family (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H) :
    Family (TripleLowRankCover.Params p) (Fin m) (Fin m) 3 :=
  fun l i j => TripleLowRankCover.chart s t p l i j

theorem family_minrank (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H)
    (u : TripleLowRankCover.Params p → ℂ) (F : Tensor (Fin m))
    (c : ℂ) (hc : c≠0)
    (hu : ∀ l i j,eval u (TripleLowRankCover.chart s t p l i j)=c*F (l,i,j))
    (hf : ∀ x : Vec,x≠0 → 3 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (evalFamily (family s t p) u) := by
  have he : evalFamily (family s t p) u =
      fun l : Fin 3 => fun i j => c*F (l,i,j) := by
    funext l i j
    exact hu l i j
  rw [he]
  exact three_intrinsic F c hc hf

theorem family_radial (s t : Fin m → ℂ) (p : TripleLowRankCover.Pattern m H)
    (u : TripleLowRankCover.Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ)
    (hu : ∀ l i j,eval u (TripleLowRankCover.chart s t p l i j)=c*F (l,i,j))
    (v : Points m E → ℂ) (hrad : Radial v F) (r : Fin E) :
    (MultiRadialSelection.rows (evalFamily (family s t p) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Fin m,(∑ i : Fin m,
    eval u (TripleLowRankCover.chart s t p l i j)*v (r,.inl i))*v (r,.inr j))=0
  simp_rw [hu]
  have he : (∑ j : Fin m,(∑ i : Fin m,c*F (l,i,j)*v (r,.inl i))*v (r,.inr j))=
      c*(∑ i : Fin m,∑ j : Fin m,F (l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,hrad r l,mul_zero]

set_option maxHeartbeats 1000000 in
/-- The stronger three-equation gate with the exact original total
radial count. It does not assert local overmark corank or global
grouped detector, which require their own proofs. -/
theorem rank_open (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hH : H ≤ m-1)
    (hE : 4*m-4 ≤ m+E) (hbudget : budget m H ≤ 3*E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hmin⟩ := three_minrank_open (E:=E) s t hg hm hE
  let K := {p : TripleLowRankCover.Pattern m H //
    Nat.card (TripleLowRankCover.Params p)<budget m H}
  let : Fintype K := Fintype.ofFinite _
  have hcard (p : K) :
      Fintype.card (TripleLowRankCover.Params p.val)<Fintype.card (Fin E)*3 := by
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin,mul_comm E 3]
    exact p.property.trans_le hbudget
  choose B hB hbad using fun p : K =>
    MultiRadialIncidence.multi_radial_relation (R:=Fin E)
      (family s t p.val) (by simpa only [Fintype.card_fin] using hm)
      (by simpa only [Fintype.card_fin] using hm) (hcard p)
  refine ⟨A*(∏ p,B p),mul_ne_zero hA
    (Finset.prod_ne_zero_iff.mpr (fun p _ => hB p)),?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul,map_prod] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  have hminF := hmin v ha F hF hrad hn
  by_contra! hr
  have hnonzero : contraction F x≠0 := by
    intro hz
    have hh := hminF x hx
    rw [hz,Matrix.rank_zero] at hh
    omega
  obtain ⟨p,u,c,hc,hp,hu⟩ := TripleLowRankCover.covers s t hg F hF x hx
    hnonzero H hH hr
  let k : K := ⟨p,hp⟩
  have Hzero := hbad k u v
    (family_minrank s t p u F c hc hu hminF)
    (family_radial s t p u F c hu v hrad)
  exact (Finset.prod_ne_zero_iff.mp hb k (Finset.mem_univ k)) Hzero

/-- Exact disjunction used by the existing grouped schedule verifier.
The total radial count includes the m normalized own marks. The
common-open conclusion is the same in all three branches. -/
theorem rank_open_of_gate (s t : Fin m → ℂ) (hg : Good s t)
    (hm : 3 ≤ m) (hH : 0 < H) (hHm : H ≤ m-1)
    (htotal : 3*m+2 ≤ m+E)
    (hgate : H*(2*m-H) ≤ m+E ∨ budget m H ≤ 2*E ∨
      (4*m-4 ≤ m+E ∧ budget m H ≤ 3*E)) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F≠0 →
          ∀ x : Vec,x≠0 → H < (contraction F x).rank := by
  rcases hgate with ha|h2|⟨ha,h3⟩
  · exact ambient_rank_open (E:=E) s t hg hm H hH (by omega) ha (by omega)
  · exact TripleTwoRadialGate.rank_open s t hg hm hHm (by omega) h2
  · exact rank_open s t hg hm hHm ha h3

#print axioms ambient_rank_open
#print axioms rank_open_of_gate
#print axioms three_minrank_open
#print axioms three_intrinsic
#print axioms rank_open

end ResearchVerification.Friedland.SquareH2.TripleThreeRadialGate
