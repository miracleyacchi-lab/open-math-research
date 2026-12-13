import ResearchVerification.Friedland.RectH2.LocalPathWitness
import ResearchVerification.Friedland.RectH2.PaperAssembly

/-! Faithful specialization of the original path-cap theorem (206ad431
§3) to the narrow-strip unequal-floor gate. All left lengths are zero
or one and all right lengths are positive, so the residual kernel is
zero. No generic rank or geometric premise is added. -/
namespace ResearchVerification.Friedland.RectH2.UnequalFloorWitness

open WeightedMoments LocalParameters PartialTangent
open scoped BigOperators

section Cardinalities
variable {E : Type} [Fintype E]

theorem index_card (s : E → ℕ) (extra : ℕ) :
    Fintype.card (Index s extra) =
      3*(∑ i : E,s i)+(1+extra)*Fintype.card E := by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ = ∑ i : E, (3*s i+(1+extra)) := by
      apply Finset.sum_congr rfl
      intro i _
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [Nat.mul_comm]

theorem factor_card (s : E → ℕ) :
    Fintype.card (Output s ⊕ Input s) =
      2*(∑ i : E,s i)+Fintype.card E := by
  have hO : Fintype.card (Output s) = (∑ i : E,s i)+Fintype.card E := by
    simp [Output,Fintype.card_sigma,Finset.sum_add_distrib]
  have hI : Fintype.card (Input s) = ∑ i : E,s i := by
    simp [Input,Fintype.card_sigma]
  rw [Fintype.card_sum,hO,hI]
  omega

end Cardinalities

/-- The original floor-zero left lengths. -/
def binary (u v : ℕ) : Fin u ⊕ Fin v → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

/-- Positive right lengths with the required sum. Since the left
lengths are at most one, balancing the positive lengths is unnecessary. -/
def positive (e w : ℕ) : Unit ⊕ Fin w → ℕ :=
  Sum.elim (fun _ => e+1) (fun _ => 1)

theorem binary_sum (u v : ℕ) :
    (∑ i : Fin u ⊕ Fin v,binary u v i)=u := by
  simp [binary,Fintype.sum_sum_type]

theorem positive_sum (e w : ℕ) :
    (∑ i : Unit ⊕ Fin w,positive e w i)=e+1+w := by
  simp [positive,Fintype.sum_sum_type]

theorem binary_le_one (u v : ℕ) (i : Fin u ⊕ Fin v) :
    binary u v i≤1 := by
  cases i with
  | inl j => exact le_rfl
  | inr j => exact Nat.zero_le _

theorem one_le_positive (e w : ℕ) (i : Unit ⊕ Fin w) :
    1≤positive e w i := by
  cases i with
  | inl j =>
    change 1≤e+1
    omega
  | inr j => exact le_rfl

/-- Realize the exact dimensions of the floor-zero/positive-floor
partial tangent. This is a theorem for arbitrary natural dimensions. -/
theorem binary_positive_witness (u v e w b T q p : ℕ)
    (hpq : p≤q) (hq : q=5*u+2*v) (hb : b=3*u+v)
    (hp : p=3*e+4*w+4) (hT : T=2*e+3*w+3) :
    Witness b T q p := by
  classical
  have hunit : Fintype.card Unit=1 := by decide
  apply LocalPathWitness.witness_of_paths (binary u v) (positive e w) b T q p hpq
  · simp only [index_card,binary_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  · simp only [index_card,positive_sum,Fintype.card_sum,hunit,Fintype.card_fin]
    omega
  · rw [factor_card]
    simp only [binary_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  · rw [factor_card]
    simp only [positive_sum,Fintype.card_sum,hunit,Fintype.card_fin]
    omega
  · intro i j
    have hz : binary u v i-positive e w j=0 :=
      Nat.sub_eq_zero_of_le ((binary_le_one u v i).trans (one_le_positive e w j))
    rw [hz]
    exact Nat.zero_le _
  · have hz (i : Fin u ⊕ Fin v) (j : Unit ⊕ Fin w) :
        binary u v i-positive e w j=0 :=
      Nat.sub_eq_zero_of_le ((binary_le_one u v i).trans (one_le_positive e w j))
    simp only [hz,Finset.sum_const_zero,Nat.zero_le]

/-- The exact unequal gate of the assembled paper: left floor zero,
right floor at least one, no remaining conditional rank hypothesis. -/
theorem unequal_gate (b T q p : ℕ) (h : NarrowChart b T q p)
    (hu : UnequalFloor T p) : Witness b T q p := by
  let u : ℕ := (A b q).toNat
  let v : ℕ := (G b q).toNat
  let e : ℕ := (rightR T p-rightJ T p).toNat
  let w : ℕ := (rightJ T p-1).toNat
  have hu0 : 0≤A b q := le_of_lt h.left_pos
  have hv0 : 0≤G b q := le_of_lt h.positive_G
  have he0 : 0≤rightR T p-rightJ T p := sub_nonneg.mpr hu.2
  have hw0 : 0≤rightJ T p-1 := by have hh := hu.1; omega
  have hU : (u:ℤ)=A b q := Int.toNat_of_nonneg hu0
  have hV : (v:ℤ)=G b q := Int.toNat_of_nonneg hv0
  have hE : (e:ℤ)=rightR T p-rightJ T p := Int.toNat_of_nonneg he0
  have hW : (w:ℤ)=rightJ T p-1 := Int.toNat_of_nonneg hw0
  have hqz : (q:ℤ)=5*(u:ℤ)+2*(v:ℤ) := by
    rw [hU,hV]
    exact (signed_identities b T q p).1
  have hbz : (b:ℤ)=3*(u:ℤ)+(v:ℤ) := by
    rw [hU,hV]
    exact (signed_identities b T q p).2.1
  have hpz : (p:ℤ)=3*(e:ℤ)+4*(w:ℤ)+4 := by
    rw [hE,hW]
    unfold rightJ rightV rightR
    ring
  have hTz : (T:ℤ)=2*(e:ℤ)+3*(w:ℤ)+3 := by
    rw [hE,hW]
    unfold rightJ rightV rightR
    ring
  exact binary_positive_witness u v e w b T q p h.owners_le
    (by exact_mod_cast hqz) (by exact_mod_cast hbz)
    (by exact_mod_cast hpz) (by exact_mod_cast hTz)

/-- The existing exact assembly with the unequal branch supplied by
the actual local theorem; only the other four paper gates remain. -/
theorem exact_of_four_gates
    (outside : ∀ b c : ℕ,5≤b → b+1<c → c<2*(b-1) →
      ¬ (26*b<15*expected b c ∧ 4*expected b c<7*b) →
        ComplexWitness b c (expected b c))
    (dense : ∀ b T q p : ℕ,NarrowChart b T q p →
      DenseRight T p → Witness b T q p)
    (aligned : ∀ b T q p : ℕ,NarrowChart b T q p →
      Aligned T p → Witness b T q p)
    (unbalanced : ∀ b T q p : ℕ,NarrowChart b T q p →
      Unbalanced T p → Witness b T q p) : H2Exact :=
  PaperAssembly.exact_of_paper_gates ⟨outside,dense,unequal_gate,aligned,unbalanced⟩

#print axioms index_card
#print axioms factor_card
#print axioms binary_sum
#print axioms positive_sum
#print axioms binary_le_one
#print axioms one_le_positive
#print axioms binary_positive_witness
#print axioms unequal_gate
#print axioms exact_of_four_gates
end ResearchVerification.Friedland.RectH2.UnequalFloorWitness
