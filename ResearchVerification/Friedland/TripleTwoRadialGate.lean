import ResearchVerification.Friedland.TripleLowRankCover
import ResearchVerification.Friedland.MultiRadialIncidence

/-! The two-equation branch of the triple minrank gate in the
existing square H2 proof. In the normalized situation m own
pairs are fixed and E is the number of EXTERNAL pairs.
Use the ambient rank-one gate plus the finite support detector
to ensure every nonzero contraction has rank >=2, then restrict
to two first-axis slices and apply actual multi-radial incidence.
The full low-rank locus is covered by the marked and unmarked
projective charts. No independence assumption on their entries. -/

namespace ResearchVerification.Friedland.TripleTwoRadialGate

open TripleOwnConormal TripleDirectionCharts TripleMinrankOpen
open TripleLowRankCover MultiRadialPairCharts MvPolynomial
open scoped BigOperators

variable {m E H : ℕ}

def axis (l : Fin 2) : Fin 3 := Fin.castLE (by decide : 2 ≤ 3) l

def extend (a : Fin 2 → ℂ) : Vec := ![a 0,a 1,0]

theorem extend_nonzero (a : Fin 2 → ℂ) (ha : a ≠ 0) : extend a ≠ 0 := by
  intro hz
  apply ha
  funext l
  fin_cases l
  · exact congrFun hz (0 : Fin 3)
  · exact congrFun hz (1 : Fin 3)

theorem two_combination (F : Tensor (Fin m)) (c : ℂ) (a : Fin 2 → ℂ) :
    MultiRadialSelection.combination (fun l i j => c*F (axis l,i,j)) a =
      c • (contraction F (extend a)).transpose := by
  ext j i
  change (∑ l : Fin 2,a l*(c*F (axis l,i,j))) =
    c*(∑ l : Fin 3,extend a l*F (l,i,j))
  rw [Fin.sum_univ_two,Fin.sum_univ_three]
  change a 0*(c*F (0,i,j))+a 1*(c*F (1,i,j)) =
    c*(a 0*F (0,i,j)+a 1*F (1,i,j)+0*F (2,i,j))
  ring

theorem two_intrinsic (F : Tensor (Fin m)) (c : ℂ) (hc : c ≠ 0)
    (hF : ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (fun l : Fin 2 => fun i j => c*F (axis l,i,j)) := by
  intro a ha
  rw [two_combination,Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero hc),Matrix.rank_transpose]
  exact hF (extend a) (extend_nonzero a ha)

noncomputable def family (s t : Fin m → ℂ) (p : Pattern m H) :
    Family (Params p) (Fin m) (Fin m) 2 :=
  fun l i j => chart s t p (axis l) i j

theorem family_minrank (s t : Fin m → ℂ) (p : Pattern m H)
    (u : Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ) (hc : c ≠ 0)
    (hu : ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j))
    (hF : ∀ x : Vec,x ≠ 0 → 2 ≤ (contraction F x).rank) :
    MultiRadialSelection.Minrank (evalFamily (family s t p) u) := by
  have he : evalFamily (family s t p) u =
      fun l : Fin 2 => fun i j => c*F (axis l,i,j) := by
    funext l i j
    exact hu (axis l) i j
  rw [he]
  exact two_intrinsic F c hc hF

theorem family_radial (s t : Fin m → ℂ) (p : Pattern m H)
    (u : Params p → ℂ) (F : Tensor (Fin m)) (c : ℂ)
    (hu : ∀ l i j,eval u (chart s t p l i j)=c*F (l,i,j))
    (v : Points m E → ℂ) (hrad : Radial v F) (r : Fin E) :
    (MultiRadialSelection.rows (evalFamily (family s t p) u)
      (fun i => v (r,.inl i))).mulVec (fun j => v (r,.inr j))=0 := by
  funext l
  change (∑ j : Fin m,(∑ i : Fin m,eval u (chart s t p (axis l) i j)*
    v (r,.inl i))*v (r,.inr j))=0
  simp_rw [hu]
  have h : (∑ j : Fin m,(∑ i : Fin m,c*F (axis l,i,j)*v (r,.inl i))*
      v (r,.inr j))=
      c*(∑ i : Fin m,∑ j : Fin m,F (axis l,i,j)*v (r,.inl i)*v (r,.inr j)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,hrad r (axis l),mul_zero]

set_option maxHeartbeats 1000000 in
/-- Common open gate, with the actual same E pairs for the ambient
minrank, sparse detection, and all projective tensor charts.
The theorem proves the two-equation inequality branch only.
The original proof's stronger total-pair three-equation gate and
the global allocation remain separate obligations. -/
theorem rank_open (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t)
    (hm : 3 ≤ m) (hH : H ≤ m-1)
    (hE : 2*m-1 ≤ E) (hbudget : budget m H ≤ 2*E) :
    ∃ Q : MvPolynomial (Points m E) ℂ,Q ≠ 0 ∧
      ∀ v : Points m E → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → H < (contraction F x).rank := by
  classical
  obtain ⟨A,hA,hmin⟩ := two_minrank_open (E:=E) s t hg hm hE
  let K := {p : Pattern m H // Nat.card (Params p)<budget m H}
  let : Fintype K := Fintype.ofFinite _
  have hcard (p : K) : Fintype.card (Params p.val)<Fintype.card (Fin E)*2 := by
    rw [← Nat.card_eq_fintype_card,Fintype.card_fin,← two_mul]
    exact p.property.trans_le hbudget
  choose B hB hbad using fun p : K =>
    MultiRadialIncidence.multi_radial_relation (R:=Fin E)
      (family s t p.val) (by simpa only [Fintype.card_fin] using (show 2≤m by omega))
      (by simpa only [Fintype.card_fin] using (show 2≤m by omega)) (hcard p)
  refine ⟨A*(∏ p,B p),mul_ne_zero hA
    (Finset.prod_ne_zero_iff.mpr (fun p _ => hB p)),?_⟩
  intro v hv F hF hrad hn x hx
  rw [map_mul,map_prod] at hv
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  have hminF := hmin v ha F hF hrad hn
  by_contra! hr
  have hnonzero : contraction F x ≠ 0 := by
    intro h
    have hh := hminF x hx
    rw [h,Matrix.rank_zero] at hh
    omega
  obtain ⟨p,u,c,hc,hp,hu⟩ := TripleLowRankCover.covers s t hg F hF x hx
    hnonzero H hH hr
  let k : K := ⟨p,hp⟩
  have Hzero := hbad k u v
    (family_minrank s t p u F c hc hu hminF)
    (family_radial s t p u F c hu v hrad)
  exact (Finset.prod_ne_zero_iff.mp hb k (Finset.mem_univ k)) Hzero

#print axioms two_intrinsic
#print axioms family_radial
#print axioms rank_open

end ResearchVerification.Friedland.TripleTwoRadialGate
