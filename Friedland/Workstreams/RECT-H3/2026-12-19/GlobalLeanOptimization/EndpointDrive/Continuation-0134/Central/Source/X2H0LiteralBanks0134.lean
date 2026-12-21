import X2LiteralDonor0134
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.X2

variable {K B C Q T S W WP U UC I J : Type*} [Field K]
variable [Fintype B] [Fintype C]

/-- The leading donor i contributes P usual labels, p copies of W,
and the optional special label with the restricted W'. -/
inductive PrimaryMark0134 (B T W WP : Type*)
  | basicOrd : B → PrimaryMark0134 B T W WP
  | specialOrd : T → PrimaryMark0134 B T W WP
  | basicDiff : B → W → PrimaryMark0134 B T W WP
  | specialDiff : T → WP → PrimaryMark0134 B T W WP

def primaryMarkPerm0134 (π : Equiv.Perm B) : Equiv.Perm (PrimaryMark0134 B T W WP) where
  toFun
    | .basicOrd b => .basicOrd (π b)
    | .specialOrd t => .specialOrd t
    | .basicDiff b w => .basicDiff (π b) w
    | .specialDiff t w => .specialDiff t w
  invFun
    | .basicOrd b => .basicOrd (π.symm b)
    | .specialOrd t => .specialOrd t
    | .basicDiff b w => .basicDiff (π.symm b) w
    | .specialDiff t w => .specialDiff t w
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

def primaryColumn0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    (w : W → B → K) (ws : WP → B → K) :
    PrimaryMark0134 B T W WP → I × J → K
  | .basicOrd b => ordinary0134 D (.inl b)
  | .specialOrd t => ordinary0134 D (.inr (.inr t))
  | .basicDiff b l => primaryDifference0134 D (.inl b) (w l)
  | .specialDiff t l => primaryDifference0134 D (.inr (.inr t)) (ws l)

/-- The secondary donor j contributes q usual labels and q copies of
D₀W, plus the optional special usual label and D* of its retained block. -/
inductive SecondaryMark0134 (Q S U UC : Type*)
  | routineOrd : Q → SecondaryMark0134 Q S U UC
  | specialOrd : S → SecondaryMark0134 Q S U UC
  | routineDiff : Q → U → SecondaryMark0134 Q S U UC
  | specialDiff : S → UC → SecondaryMark0134 Q S U UC

def secondaryColumn0134 (D : LiteralDonor0134 K C (Q ⊕ S) I J)
    (s₀ : K) (w : U → C → K) (wc : UC → C → K) :
    SecondaryMark0134 Q S U UC → I × J → K
  | .routineOrd q => ordinary0134 D (.inr (.inl q))
  | .specialOrd s => ordinary0134 D (.inr (.inr s))
  | .routineDiff q l => secondaryDifference0134 D s₀ (.inl q) (w l)
  | .specialDiff s l => secondaryDifference0134 D (D.slope (.inr (.inr s))) (.inr s) (wc l)

theorem primary_bank_relabel0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    (π : Equiv.Perm B) (w : W → B → K) (ws : WP → B → K)
    (g : PrimaryMark0134 B T W WP) :
    primaryColumn0134 (D.relabel π) (fun l => coordRelabel π (w l))
      (fun l => coordRelabel π (ws l)) (primaryMarkPerm0134 π g) =
        primaryColumn0134 D w ws g := by
  cases g with
  | basicOrd b =>
      exact literal_ordinary_relabel0134 D π (.inl b)
  | specialOrd t =>
      exact literal_ordinary_relabel0134 D π (.inr (.inr t))
  | basicDiff b l =>
      exact literal_primary_difference_relabel0134 D π (.inl b) (w l)
  | specialDiff t l =>
      exact literal_primary_difference_relabel0134 D π (.inr (.inr t)) (ws l)

theorem secondary_bank_relabel0134 (D : LiteralDonor0134 K C (Q ⊕ S) I J)
    (π : Equiv.Perm C) (s₀ : K) (w : U → C → K) (wc : UC → C → K)
    (g : SecondaryMark0134 Q S U UC) :
    secondaryColumn0134 (D.relabel π) s₀ (fun l => coordRelabel π (w l))
      (fun l => coordRelabel π (wc l)) g =
        secondaryColumn0134 D s₀ w wc g := by
  cases g with
  | routineOrd q =>
      exact literal_ordinary_relabel0134 D π (.inr (.inl q))
  | specialOrd s =>
      exact literal_ordinary_relabel0134 D π (.inr (.inr s))
  | routineDiff q l =>
      exact literal_secondary_difference_relabel0134 D π s₀ (.inl q) (w l)
  | specialDiff s l =>
      exact literal_secondary_difference_relabel0134 D π (D.slope (.inr (.inr s))) (.inr s) (wc l)

variable {Q' : Type*}

/-- The actual shapes of the leading and secondary lists are retained as
separate labels. No independence or arbitrary same-dimensional H0 assumed. -/
def literalCoreColumn0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    (D' : LiteralDonor0134 K C (Q' ⊕ S) I J)
    (w : W → B → K) (ws : WP → B → K)
    (s₀ : K) (v : U → C → K) (vc : UC → C → K) :
    PrimaryMark0134 B T W WP ⊕ SecondaryMark0134 Q' S U UC → I × J → K
  | .inl l => primaryColumn0134 D w ws l
  | .inr l => secondaryColumn0134 D' s₀ v vc l

theorem literal_core_columns_relabel0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    (D' : LiteralDonor0134 K C (Q' ⊕ S) I J)
    (w : W → B → K) (ws : WP → B → K)
    (s₀ : K) (v : U → C → K) (vc : UC → C → K)
    (π : Equiv.Perm B) (τ : Equiv.Perm C)
    (g : PrimaryMark0134 B T W WP ⊕ SecondaryMark0134 Q' S U UC) :
    literalCoreColumn0134 (D.relabel π) (D'.relabel τ)
      (fun l => coordRelabel π (w l)) (fun l => coordRelabel π (ws l))
      s₀ (fun l => coordRelabel τ (v l)) (fun l => coordRelabel τ (vc l))
      ((Equiv.sumCongr (primaryMarkPerm0134 π) (Equiv.refl _)) g) =
      literalCoreColumn0134 D D' w ws s₀ v vc g := by
  cases g with
  | inl l => exact primary_bank_relabel0134 D π w ws l
  | inr l => exact secondary_bank_relabel0134 D' τ s₀ v vc l

private theorem span_eq_of_renaming0134 {G : Type*} (e : Equiv.Perm G)
    (f g : G → I × J → K) (h : ∀ i,g (e i)=f i) :
    Submodule.span K (Set.range g)=Submodule.span K (Set.range f) := by
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e.symm i, (h (e.symm i)).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  · rintro ⟨i,rfl⟩
    exact ⟨e i,h i⟩

/-- Equality in the same ambient receiver, for the complete literal
list (78), not just the ranks of three coefficient subspaces. -/
theorem literal_core_span_relabel0134 (D : LiteralDonor0134 K B (Q ⊕ T) I J)
    (D' : LiteralDonor0134 K C (Q' ⊕ S) I J)
    (w : W → B → K) (ws : WP → B → K)
    (s₀ : K) (v : U → C → K) (vc : UC → C → K)
    (π : Equiv.Perm B) (τ : Equiv.Perm C) :
    Submodule.span K (Set.range (literalCoreColumn0134 (D.relabel π) (D'.relabel τ)
      (fun l => coordRelabel π (w l)) (fun l => coordRelabel π (ws l))
      s₀ (fun l => coordRelabel τ (v l)) (fun l => coordRelabel τ (vc l)))) =
    Submodule.span K (Set.range (literalCoreColumn0134 D D' w ws s₀ v vc)) :=
  span_eq_of_renaming0134 (Equiv.sumCongr (primaryMarkPerm0134 π) (Equiv.refl _)) _ _
    (literal_core_columns_relabel0134 D D' w ws s₀ v vc π τ)

#print axioms primary_bank_relabel0134
#print axioms secondary_bank_relabel0134
#print axioms literal_core_columns_relabel0134
#print axioms literal_core_span_relabel0134

end RectangularH3.X2
