import ResearchVerification.Friedland.SquareH2.AffinePivotChart
import ResearchVerification.Friedland.MultiRadialFiniteCover

/-! Parallel affine recovery on a shared old parameter domain.
This is the denominator bookkeeping needed for steps 3 and 4 of
pencil-group-pivot-cover. Each actual dependent label uses its own
selected pivot and free coordinates, but the old parameters occur
only once. The target of each affine system is polynomial in those
old parameters, so it costs no independent vector of its own. -/

namespace ResearchVerification.Friedland.SquareH2.ParallelAffinePivot

open MvPolynomial
open scoped BigOperators

variable {R J P : Type} {I : R → Type} {k : R → ℕ}

abbrev Rows (I : R → Type) (k : R → ℕ) := ∀ r,Fin (k r) ↪ I r
abbrev Cols (J : Type) (k : R → ℕ) := ∀ r : R,Fin (k r) ↪ J
abbrev Params (P : Type) (e : Cols J k) :=
  P ⊕ (Σ r : R,KernelPivotChart.Outside (e r))

abbrev MatPoly (I : R → Type) (J P : Type) :=
  ∀ r,I r → J → MvPolynomial P ℂ

abbrev RhsPoly (I : R → Type) (P : Type) :=
  ∀ r,I r → MvPolynomial P ℂ

def lift (e : Cols J k) (r : R) :
    KernelPivotChart.Param P (e r) → Params P e :=
  Sum.elim Sum.inl (fun a => .inr ⟨r,a⟩)

def pack (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ) :
    Params P e → ℂ :=
  Sum.elim x (fun q => y q.1 q.2.val)

noncomputable def denAt (A : MatPoly I J P) (r : Rows I k)
    (e : Cols J k) (t : R) : MvPolynomial (Params P e) ℂ :=
  rename (lift e t) (KernelPivotChart.den (A t) (r t) (e t))

noncomputable def numAt [Fintype J] (A : MatPoly I J P) (b : RhsPoly I P)
    (r : Rows I k) (e : Cols J k) (t : R) (j : J) :
    MvPolynomial (Params P e) ℂ :=
  rename (lift e t) (AffinePivotChart.numerator (A t) (b t) (r t) (e t) j)

noncomputable def den [Fintype R] (A : MatPoly I J P)
    (r : Rows I k) (e : Cols J k) : MvPolynomial (Params P e) ℂ :=
  ∏ t,denAt A r e t

noncomputable def otherDen [Fintype R] (A : MatPoly I J P)
    (r : Rows I k) (e : Cols J k) (t : R) :
    MvPolynomial (Params P e) ℂ := by
  classical
  exact ∏ s ∈ Finset.univ.erase t,denAt A r e s

noncomputable def numerator [Fintype R] [Fintype J]
    (A : MatPoly I J P) (b : RhsPoly I P) (r : Rows I k)
    (e : Cols J k) (t : R) (j : J) :
    MvPolynomial (Params P e) ℂ :=
  numAt A b r e t j*otherDen A r e t

/-- All selected pivot equations use the same old specialization.
The recovered coordinates have one common nonzero denominator. -/
theorem recover [Fintype R] [Fintype J]
    (A : MatPoly I J P) (b : RhsPoly I P)
    (r : Rows I k) (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ)
    (hy : ∀ t,Matrix.mulVec (fun i j => eval x (A t i j)) (y t)=
      fun i => eval x (b t i))
    (hd : ∀ t,Matrix.det (fun i j : Fin (k t) =>
      eval x (A t (r t i) (e t j))) ≠ 0) :
    eval (pack e x y) (den A r e) ≠ 0 ∧
      ∀ t j,eval (pack e x y) (numerator A b r e t j)=
        eval (pack e x y) (den A r e)*y t j := by
  classical
  let u := pack e x y
  have hl (t : R) : u ∘ lift e t=KernelPivotChart.pack (e t) x (y t) := by
    funext a
    cases a <;> rfl
  have H (t : R) := AffinePivotChart.numerator_recovers
    (A t) (b t) (r t) (e t) x (y t) (hy t) (hd t)
  have hden (t : R) : eval u (denAt A r e t) ≠ 0 := by
    simpa only [denAt,eval_rename,hl] using (H t).1
  have hnum (t : R) (j : J) : eval u (numAt A b r e t j)=
      eval u (denAt A r e t)*y t j := by
    simpa only [numAt,denAt,eval_rename,hl] using (H t).2 j
  have hD : eval u (den A r e) ≠ 0 := by
    rw [den,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun t _ => hden t)
  refine ⟨hD,?_⟩
  intro t j
  have hp : otherDen A r e t*denAt A r e t=den A r e := by
    unfold otherDen den
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ t)
  have he := congrArg (eval u) hp
  rw [map_mul] at he
  change eval u (numerator A b r e t j)=eval u (den A r e)*y t j
  rw [numerator,map_mul,hnum]
  calc
    _ = (eval u (otherDen A r e t)*eval u (denAt A r e t))*y t j := by ring
    _ = _ := by rw [he]

/-- Choose each actual pivot from its own evaluated matrix, without
enlarging the shared parameter space. -/
theorem covers [Fintype R] [Fintype J] [∀ t,Fintype (I t)]
    (A : MatPoly I J P) (b : RhsPoly I P)
    (x : P → ℂ) (y : R → J → ℂ)
    (hy : ∀ t,Matrix.mulVec (fun i j => eval x (A t i j)) (y t)=
      fun i => eval x (b t i))
    (hk : ∀ t,k t ≤ Matrix.rank (fun i j => eval x (A t i j))) :
    ∃ (r : Rows I k) (e : Cols J k),
      eval (pack e x y) (den A r e) ≠ 0 ∧
        ∀ t j,eval (pack e x y) (numerator A b r e t j)=
          eval (pack e x y) (den A r e)*y t j := by
  classical
  choose r e hp using fun t => RankPivotSelection.exists_minor
    ((fun i j => eval x (A t i j)) : Matrix (I t) J ℂ) (k t) (hk t)
  exact ⟨r,e,recover A b r e x y hy hp⟩

open scoped Classical in
theorem param_card [Fintype P] [Fintype R] [Fintype J]
    (e : Cols J k) :
    Fintype.card (Params P e)=Fintype.card P+
      ∑ t : R,(Fintype.card J-k t) := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact MultiRadialFiniteCover.outside_card (e t)

/-- Carry any already reconstructed polynomial numerator through
the new denominator, retaining exactly its original value. -/
theorem carry_old (e : Cols J k) (x : P → ℂ) (y : R → J → ℂ)
    (D N : MvPolynomial P ℂ) (T : MvPolynomial (Params P e) ℂ)
    (v : ℂ) (hD : eval x D ≠ 0) (hT : eval (pack e x y) T ≠ 0)
    (hN : eval x N=eval x D*v) :
    eval (pack e x y) (rename Sum.inl D*T) ≠ 0 ∧
      eval (pack e x y) (rename Sum.inl N*T)=
        eval (pack e x y) (rename Sum.inl D*T)*v := by
  have he : pack e x y ∘ Sum.inl=x := rfl
  simp only [map_mul,eval_rename,he]
  refine ⟨mul_ne_zero hD hT,?_⟩
  rw [hN]
  ring

#print axioms recover
#print axioms covers
#print axioms param_card
#print axioms carry_old

end ResearchVerification.Friedland.SquareH2.ParallelAffinePivot
