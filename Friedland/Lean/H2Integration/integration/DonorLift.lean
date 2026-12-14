import AllPathSizes

/- The rank-one divided-difference rule includes the scaled delta functions
   at donor nodes. Coincidences are killed by the shared diagonal tests. -/
section
namespace ResearchVerification.Friedland.RectH2.PoleRepairLift
open Matrix WeightedMoments ActualPathBlocks ActualNormalProjection
open scoped BigOperators
variable {G H:Type} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
set_option maxHeartbeats 3000000
theorem spans_of_mixed_poles (s:G→ℕ) (t:H→ℕ)
    (own:Index s 1→Bool) (d:Index t 0→Index s 1)
    (hown:∀ o,own (d o)=true)
    (x:Index s 1→ℂ) (hx:Function.Injective x) (hn:∀ n,x n≠0)
    (alpha:Index s 1→G→ℂ) (beta:Index t 0→H→ℂ)
    (V:Matrix (Index s 1) (Index s 1) ℂ)
    (W:Matrix (Index t 0) (Index t 0) ℂ)
    (hV:V*evaluation s 1 x alpha=1)
    (hW:W*evaluation t 0 (x ∘ d) beta=1)
    (F:Matrix (Output s) (Index s 1) ℂ)
    (h0:∀ o i,F o (colIndex s 1 i)=0)
    (h1:∀ o i,F o (oneIndex s 1 i)=0)
    (hm:∀ o i,F o (rowIndex s 1 (low s i))=if o=low s i then 1 else 0)
    (h2:∀ o i,F o (rowIndex s 1 (high s i))=if o=high s i then 1 else 0)
    (hr:(FiniteDeformation.stack (F*V) (F*V*diagonal x)).rank=
      2*Fintype.card (Output s))
    {I:Type} [Fintype I] (lam:I→ℂ) (k:I→Index s 1→ℂ)
    (hl:∀ i n o,x n≠x (d o) →
       (k i n-k i (d o))/(x n-x (d o))= -(k i n*(x (d o)-lam i)⁻¹))
    {K:Type} [Fintype K]
    (C0:Matrix (Output s) (Input t) ℂ →ₗ[ℂ] (K→ℂ))
    (hCA:∀ X,C0 (paired s t X)=0)
    (hsep:∀ X:Matrix (Input s) (Output t) ℂ,paired s t X=0 →
      C0 (∑ i, ((F*V)*diagonal (k i)*columns s 1 x alpha)*X*
        (projection t 0 W*diagonal (fun o => (x (d o)-lam i)⁻¹)*
          columns t 0 (x ∘ d) beta))=0 →
      (∀ o,(columns s 1 x alpha*X*projection t 0 W) (d o) o=0)→X=0)
    (hd:Function.Injective d) :
    PartialTangent.Spans (I:=Fin 3) (J:=Output s ⊕ Input s)
      (K:=Output t ⊕ Input t) own:= by
  classical
  apply spans_of_free_direction_chart s t own d hown x hx hn alpha beta V W
    hV hW F h0 h1 hm h2
    hr (fun n => ∑ i, k i n) C0 hCA ?_ hd
  intro X hX hp hdiag
  let A:= columns s 1 x alpha
  let B:= projection t 0 W
  let y:= x ∘ d
  have hcoinc (n:Index s 1) (o:Index t 0) (he:x n=y o) :
      (A*X*B) n o=0:= by
    have hno:n=d o:= hx he
    rw [hno]
    exact hdiag o
  have hsum (U:Finset I) :
      (F*V)*dividedWeight d x (fun n => ∑ i ∈ U,k i n)
        (A*X*B)*columns t 0 y beta =
        -(∑ i ∈ U, ((F*V)*diagonal (k i)*A)*X*
          (B*diagonal (fun o => (y o-lam i)⁻¹)*columns t 0 y beta)):= by
    induction U using Finset.induction_on with
    | empty =>
      have hz:dividedWeight d x (fun _ => 0) (A*X*B)=0:= by
        ext n o
        simp [dividedWeight]
      simp [hz]
    | @insert i U hi ih =>
      simp only [Finset.sum_insert hi]
      have hadd:dividedWeight d x (fun n => k i n+∑ j ∈ U,k j n)
          (A*X*B) = dividedWeight d x (k i) (A*X*B)+
            dividedWeight d x (fun n => ∑ j ∈ U,k j n) (A*X*B):= by
        simpa only [one_mul,one_smul] using divided_direction_add d x
          (k i) (fun n => ∑ j ∈ U,k j n) 1 (A*X*B)
      have hpole:dividedWeight d x (k i) (A*X*B)=
          -LaurentProjection.weight (k i) (fun o => (y o-lam i)⁻¹) (A*X*B) := by
        ext n o
        by_cases hh:x n=y o
        · simp [dividedWeight,LaurentProjection.weight,hcoinc n o hh]
        · simp only [dividedWeight,LaurentProjection.weight,Matrix.neg_apply]
          rw [hl i n o hh]
          simp only [y,Function.comp_apply]
          ring
      rw [hadd,Matrix.mul_add,Matrix.add_mul,ih,hpole,Matrix.mul_neg,Matrix.neg_mul,
        LaurentProjection.project_weight (F*V) A X B (columns t 0 y beta) (k i) (fun o => (y o-lam i)⁻¹),
        neg_add]
  change C0 ((F*V)*dividedWeight d x (fun n => ∑ i, k i n)
    (A*X*B)*columns t 0 y beta)=0 at hp
  rw [hsum,map_neg,neg_eq_zero] at hp
  exact hsep X hX hp hdiag

noncomputable def mixture {N P E : Type} (x : N → ℂ) (lam : P ⊕ E → ℂ)
    (c : E → ℂ) : P ⊕ E → N → ℂ := by
  classical
  exact Sum.elim (fun i n => (x n-lam (.inl i))⁻¹)
    (fun j n => if x n=lam (.inr j) then c j else 0)

theorem mixture_rule {N O P E : Type} (x : N → ℂ) (d : O → N)
    (lam : P ⊕ E → ℂ) (c : E → ℂ)
    (hp : ∀ i n,x n ≠ lam (.inl i)) (hd : ∀ i o,x (d o) ≠ lam i) :
    ∀ i n o,x n≠x (d o) →
       (mixture x lam c i n-mixture x lam c i (d o))/(x n-x (d o))=
       -(mixture x lam c i n*(x (d o)-lam i)⁻¹) := by
  classical
  rintro (i|j) n o h
  · exact RationalPoleProjection.pole_divided _ _ _ (hp i n) (hd _ o) h
  · by_cases e : x n=lam (.inr j)
    · simp only [mixture,Sum.elim_inr,if_pos e,if_neg (hd (.inr j) o),sub_zero]
      rw [e,← neg_sub,div_neg,div_eq_mul_inv]
    · simp [mixture,e,hd (.inr j) o]
#print axioms spans_of_mixed_poles
#print axioms mixture_rule
end ResearchVerification.Friedland.RectH2.PoleRepairLift
end
