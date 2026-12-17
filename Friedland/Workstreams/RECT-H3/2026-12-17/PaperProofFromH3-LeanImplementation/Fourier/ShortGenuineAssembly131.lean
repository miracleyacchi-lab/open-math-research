import ShortRawRecovery130
import FourierOffOwnerExpand130

/-! Actual short-width survivor family, before selecting the final number of
radial labels. No virtual column occurs in its indexing type. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
open RectangularH3.FortyEight.Fourier.Main
noncomputable section

abbrev Freq (m n : ℕ) := {i : Fin m // i ∈ marked129 m n}
abbrev ShortOwner (p s n : ℕ) := Fin p ⊕ Freq p s ⊕ (Fin n × Fin p)
abbrev ShortRadial (b k d : ℕ) := (Fin b × Fin k) ⊕ Freq b d

variable {p q s d n k : ℕ} {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]
abbrev SqSpace (n : ℕ) (Tail : Type*) := PaddedShort (Fin n) Tail

def lift4 (w : V4 ℂ) : SqSpace n Tail := ((w,0),0)
def liftOrd (w : V4 ℂ × (Fin n → ℂ)) : SqSpace n Tail := (w,0)

def shortOwnerX (xi dummy : ℂ) (alpha : Fin n → Fin p → ℂ) (wts : Fin p → ℂ) :
    ShortOwner p s n → SqSpace n Tail
  | .inl i => lift4 (b (xi ^ i.val))
  | .inr (.inl i) => lift4 (a (wts i.val))
  | .inr (.inr (h,i)) => liftOrd (ordMark h (alpha h i) dummy)

def shortOwnerCode (xi : ℂ) : ShortOwner p s n → Fin p → ℂ
  | .inl i => Pi.single i 1
  | .inr (.inl i) => charAt xi i.val
  | .inr (.inr (_,i)) => Pi.single i 1

def shortPairX (base : Fin q → Fin k → SqSpace n Tail) :
    ShortRadial q k d → SqSpace n Tail
  | .inl (j,l) => base j l
  | .inr _ => lift4 w

def shortPairY (zeta : ℂ) : ShortRadial q k d → Fin q → ℂ
  | .inl (j,_) => Pi.single j 1
  | .inr f => charAt zeta f.val

abbrev ShortArm (col : ShortOwner p s n → Fin q) :=
  OffRoster (fun i j => j ≠ col i)

abbrev ShortList (col : ShortOwner p s n → Fin q) :=
  (Fin p × ShortRadial q k d) ⊕ ShortArm col

def shortGenuine (xi zeta dummy : ℂ) (alpha : Fin n → Fin p → ℂ)
    (wts : Fin p → ℂ) (col : ShortOwner p s n → Fin q)
    (base : Fin q → Fin k → SqSpace n Tail) :
    ShortList (k := k) (d := d) col → Fin p → Fin q → SqSpace n Tail :=
  Sum.elim (fun t : Fin p × ShortRadial q k d =>
      rawCodedProduct (Pi.single t.1 1) (shortPairX base t.2) (shortPairY zeta t.2))
    (offArmColumn (fun i j => j ≠ col i) (shortOwnerCode xi)
      (shortOwnerX xi dummy alpha wts))

section Relation
variable (col : ShortOwner p s n → Fin q)
variable (F : ShortList (k := k) (d := d) col → ℂ)

def cArm (i : ShortOwner p s n) (j : Fin q) : ℂ :=
  paddedOffCoeff (fun t j => j ≠ col t) (fun l => F (.inr l)) i j

def cDelta (j : Fin q) (i : Fin p) (l : Fin k) : ℂ := F (.inl (i, .inl (j,l)))

def cExtra (j : Fin q) (i : Fin p) : ℂ :=
  if h : i ∈ marked129 p s then cArm col F (.inr (.inl ⟨i,h⟩)) j else 0

def cAdded (i : Fin p) (f : Fin q) : ℂ :=
  if h : f ∈ marked129 q d then F (.inl (i, .inr ⟨f,h⟩)) else 0

def cRad (zeta : ℂ) (j : Fin q) (i : Fin p) : ℂ :=
  ∑ f ∈ marked129 q d, charAt zeta f j * cAdded col F i f

theorem marked_sum_freq {m t : ℕ} {V : Type*} [AddCommMonoid V]
    (f : Fin m → V) :
    (∑ z : Freq m t, f z.val) = ∑ z ∈ marked129 m t, f z :=
  (Finset.sum_subtype (marked129 m t) (fun _ => Iff.rfl) _).symm

set_option maxHeartbeats 300000 in
theorem short_carry_eval (zeta : ℂ) (base : Fin q → Fin k → SqSpace n Tail)
    (i : Fin p) (j : Fin q) :
    (∑ l : Fin p × ShortRadial q k d, F (.inl l) •
      rawCodedProduct (Pi.single l.1 1) (shortPairX base l.2) (shortPairY zeta l.2)) i j =
    (∑ l, cDelta col F j i l • base j l) + cRad col F zeta j i • lift4 w := by
  classical
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, rawCodedProduct]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, Fintype.sum_sum_type, shortPairX, shortPairY]
    congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp [cDelta]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun l _ => by simp [Pi.single_eq_of_ne hj'.symm]
      · simp
    · rw [cRad, Finset.sum_smul]
      let f (x : Fin q) := (charAt zeta x j * cAdded col F i x) • (lift4 w : SqSpace n Tail)
      rw [show (∑ x ∈ marked129 q d, (charAt zeta x j * cAdded col F i x) •
          (lift4 w : SqSpace n Tail)) = ∑ x : Freq q d, f x.val from (marked_sum_freq f).symm]
      apply Finset.sum_congr rfl
      intro l _
      simp [f,cAdded,l.property,smul_smul,mul_comm]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun l _ => by simp [Pi.single_eq_of_ne hi'.symm]
  · simp

set_option maxHeartbeats 300000 in
theorem short_genuine_eval (xi zeta dummy : ℂ) (alpha : Fin n → Fin p → ℂ)
    (wts : Fin p → ℂ) (base : Fin q → Fin k → SqSpace n Tail)
    (i : Fin p) (j : Fin q) :
    (∑ l, F l • shortGenuine xi zeta dummy alpha wts col base l) i j =
      shortRawColumn dummy alpha (fun h u => cArm col F (.inr (.inr (h,u))) j)
        (base j) (cDelta col F j)
        (shortResidual (fun u : Fin p => xi^u.val) (fun u => cArm col F (.inl u) j)
          wts (cExtra col F j) (charAt xi) (cRad col F zeta j)) i := by
  classical
  rw [Fintype.sum_sum_type]
  change
    (∑ l : Fin p × ShortRadial q k d, F (.inl l) •
      rawCodedProduct (Pi.single l.1 1) (shortPairX base l.2) (shortPairY zeta l.2)) i j +
    (∑ l : ShortArm col, F (.inr l) • offArmColumn (fun t u => u ≠ col t)
        (shortOwnerCode xi) (shortOwnerX xi dummy alpha wts : ShortOwner p s n → SqSpace n Tail) l) i j = _
  rw [short_carry_eval col F zeta base, sum_offArmColumn_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, shortOwnerCode, shortOwnerX]
  have hord (h : Fin n) :
      (∑ u : Fin p, (cArm col F (.inr (.inr (h,u))) j * Pi.single (M := fun _ : Fin p => ℂ) u 1 i) •
          (liftOrd (ordMark h (alpha h u) dummy) : SqSpace n Tail)) =
       cArm col F (.inr (.inr (h,i))) j • liftOrd (ordMark h (alpha h i) dummy) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro u _ hu
      simp [Pi.single_eq_of_ne hu.symm]
    · simp
  change _ + ((∑ u : Fin p, (cArm col F (.inl u) j * Pi.single (M := fun _ : Fin p => ℂ) u 1 i) •
      (lift4 (b (xi^u.val)) : SqSpace n Tail)) +
      ((∑ u : Freq p s, (cArm col F (.inr (.inl u)) j * charAt xi u.val i) •
        lift4 (a (wts u.val))) +
      (∑ h : Fin n, ∑ u : Fin p,
        (cArm col F (.inr (.inr (h,u))) j * Pi.single (M := fun _ : Fin p => ℂ) u 1 i) •
          (liftOrd (ordMark h (alpha h u) dummy) : SqSpace n Tail)))) = _
  rw [Finset.sum_congr rfl (fun h _ => hord h)]
  have hbase (u : Fin p) : Pi.single (M := fun _ : Fin p => ℂ) u 1 i = if u = i then 1 else 0 := by
    by_cases h : u = i
    · subst u; simp
    · simp [h]
  simp_rw [hbase]
  let f (x : Fin p) := (cExtra col F j x * charAt xi x i) •
      (lift4 (a (wts x)) : SqSpace n Tail)
  have he : (∑ u : Freq p s, (cArm col F (.inr (.inl u)) j * charAt xi u.val i) •
       (lift4 (a (wts u.val)) : SqSpace n Tail)) = ∑ u : Fin p, f u := by
    calc
      _ = ∑ u : Freq p s, f u.val := by
        apply Finset.sum_congr rfl
        intro u _
        simp [f,cExtra,u.property]
      _ = ∑ u ∈ marked129 p s, f u := marked_sum_freq f
      _ = _ := by
        have hf : (Finset.univ : Finset (Fin p)).filter (fun u => u ∈ marked129 p s) =
            marked129 p s := by ext u; simp
        rw [← hf, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : u ∈ marked129 p s <;> simp [h,f,cExtra]
  -- The filtered sum over the chosen extra labels equals the padded sum,
  -- because absent labels carry coefficient zero.
  rw [he]
  simp only [f, shortRawColumn, shortResidual]
  rw [add_assoc]
  apply congrArg (fun v : SqSpace n Tail => (∑ l, cDelta col F j i l • base j l)+v)
  apply Prod.ext
  · simp only [lift4,liftOrd,Prod.smul_fst,Prod.fst_add,Prod.fst_sum]
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.fst_add,Prod.fst_sum]
      abel
    · simp [Prod.snd_sum]
  · simp [lift4,liftOrd,Prod.snd_sum]

end Relation
end
end RectangularH3.FortyEight.FourierShort
