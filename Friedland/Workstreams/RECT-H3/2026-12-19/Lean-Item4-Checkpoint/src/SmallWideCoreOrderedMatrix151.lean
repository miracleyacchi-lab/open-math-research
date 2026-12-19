import SmallWideCoreReduction149
import ModularLift

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
open scoped BigOperators
noncomputable section

abbrev Selected151 (p k : ℕ) := {i : Fin p // i.val < k}

abbrev OrderedRows151 (p k n m R G : ℕ) :=
  (Unselected149 p k × Fin n × Fin G) ⊕
    (Selected151 p k × Fin n × Fin m) ⊕ (Fin R × Fin m) ⊕ (Fin R × Fin p)

/-- Shared ordered coefficient matrix, both for integer witnesses and for
polynomial quotient charts. Cross tests have zero optional last rows;
diagonal tests carry the source first-factor derivative there. -/
def coreOrderedMatrix151 {K : Type*} [Semiring K] {p k n m R G : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K)
    (F : Fin p → Fin m → Fin G → K) (extra : Fin R → Fin p → Fin G → K) :
    Matrix (OrderedRows151 p k n m R G) (Fin R × Fin G) K :=
  fun eq ld => match eq with
  | .inl (i,u,d) => if ld.2=d then x ld.1 i.val * y ld.1 u else 0
  | .inr (.inl (i,u,j)) => (x ld.1 i.val * y ld.1 u) * F i.val j ld.2
  | .inr (.inr (.inl (l,j))) =>
      if ld.1=l then ∑ i, x l i * F i j ld.2 else 0
  | .inr (.inr (.inr (l,i))) => if ld.1=l then extra l i ld.2 else 0

theorem coreOrderedMatrix_map151 {K L : Type*} [Semiring K] [Semiring L] {p k n m R G : ℕ}
    (f : K →+* L) (x : Fin R → Fin p → K) (y : Fin R → Fin n → K)
    (F : Fin p → Fin m → Fin G → K) (extra : Fin R → Fin p → Fin G → K) :
    (coreOrderedMatrix151 (k := k) x y F extra).map f =
      coreOrderedMatrix151 (fun r i => f (x r i)) (fun l u => f (y l u))
        (fun i j d => f (F i j d)) (fun l i d => f (extra l i d)) := by
  ext e t
  rcases e with ⟨i,u,d⟩|⟨i,u,j⟩|⟨l,j⟩|⟨l,i⟩
  all_goals simp [coreOrderedMatrix151,Matrix.map,apply_ite]
  all_goals split_ifs <;> simp [*]

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p k : ℕ}

def actualCoreOrderedMatrix151 (D : Blocks149 n q R p) (g h : S) :
    Matrix (OrderedRows151 p k (n g) (n h) (R g) (q h)) (Fin (R g) × Fin (q h)) ℂ :=
  coreOrderedMatrix151 (fun l => D.x ⟨g,l⟩) (D.y g) (D.F h)
    (fun l i d => if e : g=h then ∑ j : Fin (n g), D.y g l j * D.F h i (e ▸ j) d else 0)

omit [Fintype S] in
theorem ordered_mem_raw_kernel151 (D : Blocks149 n q R p)
    (g h : S) (B : Fin (R g) → Fin (q h) → ℂ) (hb : OrderedCotangent149 D k g h B) :
    (actualCoreOrderedMatrix151 (k := k) D g h).mulVec (fun t => B t.1 t.2) = 0 := by
  classical
  funext e
  unfold Matrix.mulVec dotProduct actualCoreOrderedMatrix151
  rw [Fintype.sum_prod_type]
  simp only [Pi.zero_apply]
  rcases e with ⟨i,u,d⟩|⟨i,u,j⟩|⟨l,j⟩|⟨l,i⟩
  · have hh (l : Fin (R g)) :
      (∑ j : Fin (q h), (if j=d then D.x ⟨g,l⟩ i.val * D.y g l u else 0)*B l j) =
        (D.x ⟨g,l⟩ i.val * D.y g l u)*B l d := by
      simp [ite_mul, Finset.sum_ite_eq']
    simpa only [coreOrderedMatrix151,hh] using hb.1 i.val i.property u d
  · simp only [coreOrderedMatrix151]
    rw [Finset.sum_comm]
    have hh := hb.2.1 i.val i.property u j
    rw [← hh]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [coreOrderedMatrix151]
    rw [Finset.sum_eq_single l]
    · simpa [mul_comm] using hb.2.2.1 l j
    · intro v _ hv
      simp [hv]
    · simp
  · simp only [coreOrderedMatrix151]
    rw [Finset.sum_eq_single l]
    · by_cases e : g=h
      · subst h
        simpa [mul_comm] using hb.2.2.2 rfl l i
      · simp [e]
    · intro v _ hv
      simp [hv]
    · simp

/-- Generic reuse of the integer modular right-inverse lift for arbitrary
ordered witness dimensions. No explicit characteristic-zero determinants
need to be generated. -/
theorem int_matrix_injective_of_mod_transpose151 {K : Type*} [Field K] [CharZero K]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {p : ℕ} [Nontrivial (ZMod p)] (A : Matrix I J ℤ)
    (B : Matrix I J (ZMod p)) (h : Aᵀ.map (Int.castRingHom (ZMod p)) * B = 1) :
    Function.Injective (A.map (Int.castRingHom K)).mulVec := by
  have hs := RectangularH3.int_matrix_surjective_of_mod_rightInverse (F := K) Aᵀ B h
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have ht := congrArg Matrix.transpose hC
  rw [Matrix.transpose_mul,Matrix.transpose_one] at ht
  change (Cᵀ * (A.map (Int.castRingHom K))) = 1 at ht
  intro u v he
  have hh := congrArg (fun w => Cᵀ.mulVec w) he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ht,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  exact hh

#print axioms coreOrderedMatrix_map151
#print axioms ordered_mem_raw_kernel151
#print axioms int_matrix_injective_of_mod_transpose151
end
end RectangularH3.FortyEight.SmallWide
