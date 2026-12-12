import ResearchVerification.Friedland.SquareH2.EvenScheduleRealization

/-! Odd first space: one triple, then consecutive pairs. The pair
proof is reused unchanged from the parity-independent local theorem.
The triple local witness remains an explicit premise, not an axiom. -/

namespace ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization

open MvPolynomial Matrix ScheduleLabelRealization GroupedPolynomialAssembly
open scoped BigOperators Classical

variable {G : Type} [Fintype G] {s : ℕ}

def block (i : Fin (2*s+1)) : ℕ := (i.val-1)/2

/-- The first three coordinates are the actual head block. -/
def head (hs : 1 ≤ s) : Fin 3 ≃ {j : Fin (2*s+1) // block j=0} where
  toFun j := ⟨⟨j.val,by have h := j.isLt; omega⟩,by
    change (j.val-1)/2=0
    have h := j.isLt
    omega⟩
  invFun j := ⟨j.val.val,by
    have h : (j.val.val-1)/2=0 := j.property
    omega⟩
  left_inv := by intro j; apply Fin.ext; rfl
  right_inv := by intro j; apply Subtype.ext; apply Fin.ext; rfl

/-- Every positive block index has exactly two first-axis coordinates.
No additional point or dummy coordinate is introduced. -/
def pair (i : Fin s) (hi : 0 < i.val) :
    Fin 2 ≃ {j : Fin (2*s+1) // block j=i.val} where
  toFun l := ⟨⟨2*i.val+1+l.val,by
    have h := i.isLt
    have hl := l.isLt
    omega⟩,by
    change (2*i.val+1+l.val-1)/2=i.val
    have hl := l.isLt
    omega⟩
  invFun j := ⟨(j.val.val-1)%2,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro l
    apply Fin.ext
    change (2*i.val+1+l.val-1)%2=l.val
    have hl := l.isLt
    omega
  right_inv := by
    intro j
    apply Subtype.ext
    apply Fin.ext
    have h : (j.val.val-1)/2=i.val := j.property
    change 2*i.val+1+(j.val.val-1)%2=j.val.val
    omega

theorem block_lt (hs : 1 ≤ s) (i : Fin (2*s+1)) : block i < s := by
  change (i.val-1)/2 < s
  have h : i.val < 2*s+1 := i.isLt
  omega

/-- The same actual group labels and sender scales are used in all
pair blocks, even when a triple precedes them. -/
theorem local_pair (b g : G → ℕ) (m : ℕ) (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s+1) m)
    (i : Fin s) (hi : 0 < i.val)
    (hg : EvenScheduleRealization.Gate b g (2*s+1) m i.val) :
    ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec :=
  EvenScheduleRealization.pair_local_witness b g (2*s+1) m i.val
    block (pair i hi) ha hm hr hg

/-- Exact odd-square global integration. The only geometric premise
not discharged by the pair proof is the single actual triple local
matrix. In particular no independent compatibility assumption or
additional witness is imposed on later pairs. -/
theorem bounded_of_head (b g : G → ℕ) (m : ℕ)
    (ha : 8 ≤ 2*s+1) (hm : 2*s+1 ≤ m)
    (hr : Nat.card (Points g)=SquareWidthAnchors.expected (2*s+1) m)
    (hhead : ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
      Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
        block (owner b g) Sigma.fst (code (Points g)) 0).map (eval v)).mulVec)
    (hpair : ∀ i : Fin s,0 < i.val →
      EvenScheduleRealization.Gate b g (2*s+1) m i.val) :
    SquareWidthAnchors.BoundedSquare (2*s+1) m := by
  classical
  have hlocal (i : Fin s) :
      ∃ v : P (Fin (2*s+1)) (Fin m) (Fin m) (Points g) G → ℂ,
        Function.Surjective ((localMatrix (J:=Fin m) (C:=Fin m)
          block (owner b g) Sigma.fst (code (Points g)) i.val).map (eval v)).mulVec := by
    by_cases hi : 0 < i.val
    · exact local_pair b g m ha hm hr i hi (hpair i hi)
    · have hzero : i.val=0 := by omega
      rw [hzero]
      exact hhead
  have H := GroupedPolynomialAssembly.assemble s block (owner b g) Sigma.fst
    (code (Points g)) (block_lt (by omega)) hlocal
  let er : Fin (SquareWidthAnchors.expected (2*s+1) m) ≃ Points g :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hr])
  apply GenericSquareGrowth.bounded_of_spans
  exact GenericSquareGrowth.reindex (Equiv.refl _) (Equiv.refl _) er H

#print axioms head
#print axioms pair
#print axioms local_pair
#print axioms bounded_of_head

end ResearchVerification.Friedland.SquareH2.OddPairScheduleRealization
