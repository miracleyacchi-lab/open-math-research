import ResearchVerification.Friedland.MultiRadialPairCharts

/-! Finite chart patterns for all pairs on the intrinsic minimum
contraction rank stratum. Each chart is rearranged to a common
P summand and its private free coordinates. No new copy of the
original matrix-family parameters is introduced for another pair. -/

namespace ResearchVerification.Friedland.MultiRadialFiniteCover

open MvPolynomial MultiRadialPairCharts
open scoped BigOperators

abbrev FullPattern (C : Type) (d : ℕ) :=
  (Fin d ↪ Fin d) × (Fin d ↪ C)

abbrev DefPattern (J C : Type) (d : ℕ) :=
  Σ j : Fin d,
    (Fin j.val ↪ Fin d) × Fin d ×
      (Fin d ↪ C) × (Fin d ↪ J) ×
      (Fin j.val ↪ Fin d) × (Fin j.val ↪ C)

abbrev Pattern (J C : Type) (d : ℕ) :=
  FullPattern C d ⊕ DefPattern J C d

variable {P J C : Type} {d : ℕ}

def Param (P : Type) : Pattern J C d → Type
  | .inl (_,e) => FullParam P J e
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ => DefParam (d:=d) (j:=j.val) P eY eZ

def Free : Pattern J C d → Type
  | .inl (_,e) => J ⊕ KernelPivotChart.Outside e
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ =>
    Fin j.val ⊕ (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ)

noncomputable instance [Fintype J] [Fintype C]
    (p : Pattern J C d) : Fintype (Free p) := by
  classical
  rcases p with ⟨r,e⟩|⟨j,e,k,rY,eY,rZ,eZ⟩
  · exact inferInstanceAs (Fintype (J ⊕ KernelPivotChart.Outside e))
  · exact inferInstanceAs (Fintype (Fin j.val ⊕
      (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ)))

def rearrange (P : Type) (p : Pattern J C d) : Param P p ≃ P ⊕ Free p :=
  match p with
  | .inl (_,e) => Equiv.sumAssoc P J (KernelPivotChart.Outside e)
  | .inr ⟨j,_,_,_,eY,_,eZ⟩ =>
      (Equiv.sumAssoc (P ⊕ Fin j.val) (KernelPivotChart.Outside eY)
        (KernelPivotChart.Outside eZ)).trans
        (Equiv.sumAssoc P (Fin j.val)
          (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ))

noncomputable def original [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) : PairChart (Param P p) J C :=
  match p with
  | .inl (r,e) => fullChart F r e
  | .inr ⟨_,e,k,rY,eY,rZ,eZ⟩ => deficientChart F e k rY eY rZ eZ

noncomputable def chart [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) : PairChart (P ⊕ Free p) J C where
  den := rename (rearrange P p) (original F p).den
  num := fun w => rename (rearrange P p) ((original F p).num w)

/-- Transfer a genuine recovery, keeping the actual original
parameters fixed and retaining only the local free coordinates. -/
theorem rearranged_recovers [Fintype J] [Fintype C]
    (F : Family P J C d) (p : Pattern J C d) (x : P → ℂ)
    (u : Param P p → ℂ) (y : J → ℂ) (z : C → ℂ)
    (hx : ∀ a,u ((rearrange P p).symm (.inl a))=x a)
    (hu : Recovers (original F p) u y z) :
    ∃ v : Free p → ℂ,Recovers (chart F p) (Sum.elim x v) y z := by
  let E := rearrange P p
  let v : Free p → ℂ := fun a => u (E.symm (.inr a))
  have H : Sum.elim x v ∘ E=u := by
    funext a
    obtain ⟨b,rfl⟩ := E.symm.surjective a
    cases b with
    | inl b =>
      change Sum.elim x v (E (E.symm (.inl b)))=u (E.symm (.inl b))
      rw [E.apply_symm_apply]
      exact (hx b).symm
    | inr b =>
      change Sum.elim x v (E (E.symm (.inr b)))=u (E.symm (.inr b))
      rw [E.apply_symm_apply]
      rfl
  refine ⟨v,?_,?_⟩
  · simpa only [chart,eval_rename,H,E] using hu.1
  · intro a
    simpa only [chart,eval_rename,H,E] using hu.2 a

/-- Every bad pair on the intrinsic minrank stratum is covered by
one of the finite family of charts with the original x summand fixed. -/
theorem covers [Fintype J] [Fintype C]
    (F : Family P J C d) (x : P → ℂ)
    (hmin : MultiRadialSelection.Minrank (evalFamily F x))
    (y : J → ℂ) (z : C → ℂ)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0) :
    ∃ (p : Pattern J C d) (v : Free p → ℂ),
      Recovers (chart F p) (Sum.elim x v) y z := by
  classical
  let R := MultiRadialSelection.rows (evalFamily F x) y
  have hR : R.rank ≤ d := by simpa only [Fintype.card_fin] using R.rank_le_card_height
  by_cases hfull : R.rank=d
  · obtain ⟨r,e,hp,_⟩ := MultiRadialSelection.full_branch (evalFamily F x) y z hfull hz
    obtain ⟨u,hu,hrec⟩ := full_recovers F x y z r e hz hp
    let p : Pattern J C d := .inl (r,e)
    obtain ⟨v,hv⟩ := rearranged_recovers F p x u y z hu hrec
    exact ⟨p,v,hv⟩
  · have hdef : R.rank<d := by omega
    obtain ⟨e,k,lambda,rY,eY,rZ,eZ,_,hy,hY,_,hZ⟩ :=
      MultiRadialSelection.deficient_branch (evalFamily F x) hmin y z hdef hz
    obtain ⟨u,hu,hrec⟩ := deficient_recovers F e k x lambda y z
      rY eY rZ eZ hy hY hz hZ
    let p : Pattern J C d := .inr ⟨⟨R.rank,hdef⟩,e,k,rY,eY,rZ,eZ⟩
    obtain ⟨v,hv⟩ := rearranged_recovers F p x u y z hu hrec
    exact ⟨p,v,hv⟩

open scoped Classical in
theorem outside_card {A : Type} [Fintype A] {k : ℕ} (e : Fin k ↪ A) :
    Fintype.card (KernelPivotChart.Outside e)=Fintype.card A-k := by
  rw [Fintype.card_subtype_compl (fun a : A => a ∈ Set.range e)]
  have H := Fintype.card_congr (Equiv.ofInjective e e.injective)
  rw [Fintype.card_fin] at H
  rw [← H]

open scoped Classical in
/-- The private coordinate count is exactly m+n-d for either
branch. The d eliminated coordinates never reappear as free
entries of a matrix inverse. -/
theorem free_card [Fintype J] [Fintype C]
    (p : Pattern J C d) (hJ : d ≤ Fintype.card J) (hC : d ≤ Fintype.card C) :
    Fintype.card (Free p)=Fintype.card J+Fintype.card C-d := by
  rcases p with ⟨r,e⟩|⟨j,e,k,rY,eY,rZ,eZ⟩
  · change Fintype.card (J ⊕ KernelPivotChart.Outside e)=_
    have h := outside_card e
    rw [Fintype.card_sum]
    simp only [← Nat.card_eq_fintype_card] at h ⊢ hJ hC
    omega
  · change Fintype.card (Fin j.val ⊕
      (KernelPivotChart.Outside eY ⊕ KernelPivotChart.Outside eZ))=_
    have hY := outside_card eY
    have hZ := outside_card eZ
    have hj := j.isLt
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    simp only [← Nat.card_eq_fintype_card] at hY hZ ⊢ hJ hC
    omega

#print axioms rearranged_recovers
#print axioms covers
#print axioms free_card

end ResearchVerification.Friedland.MultiRadialFiniteCover
