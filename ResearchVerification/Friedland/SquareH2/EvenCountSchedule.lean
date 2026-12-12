import ResearchVerification.Friedland.SquareH2.EvenScheduleRealization
import ResearchVerification.Friedland.SquareH2.StructuredClosedBudget

/-! Compact literal group counts for the finite even regions of the
existing square proof. A row stores how many groups of each size
1,...,6 occur in a block. Actual labels are dependent finite indices.
Every arithmetic test is a decidable bounded natural proposition;
the soundness theorem uses the original local detector, not a
numerical rank oracle. -/

namespace ResearchVerification.Friedland.SquareH2.EvenCountSchedule

open ScheduleLabelRealization EvenScheduleRealization SquareWidthAnchors
open scoped BigOperators Nat

variable {s : ℕ}

abbrev Counts (s : ℕ) := Fin s → Fin 6 → ℕ
abbrev Large := {j : Fin 6 // 2 ≤ j.val+1}
abbrev Block (C : Counts s) (i : Fin s) := Σ j : Fin 6,Fin (C i j)
abbrev Groups (C : Counts s) := Σ i : Fin s,Block C i

def owner (C : Counts s) (j : Groups C) : ℕ := j.1.val
def size (C : Counts s) (j : Groups C) : ℕ := j.2.1.val+1

def marks (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*C i j

def incoming (C : Counts s) (i : Fin s) : ℕ :=
  ∑ j : Fin 6,(j.val+1)*j.val*C i j

def nextSize (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*C ⟨i.val+1,h⟩ j.val
  else 0

def nextCarry (C : Counts s) (i : Fin s) : ℕ :=
  if h : i.val+1 < s then
    ∑ j : Large,(j.val.val+1)*j.val.val*C ⟨i.val+1,h⟩ j.val
  else 0

noncomputable def ownEquiv (C : Counts s) (i : Fin s) :
    Block C i ≃ OwnGroup (owner C) i.val :=
  Equiv.ofBijective (fun t => ⟨⟨i,t⟩,rfl⟩) (by
    constructor
    · intro x y h
      exact (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2.eq
    · rintro ⟨⟨j,t⟩,hj⟩
      have he : j=i := Fin.ext hj
      subst j
      exact ⟨t,rfl⟩)

noncomputable def outEquiv (C : Counts s) (i : Fin s) (h : i.val+1 < s) :
    (Σ j : Large,Fin (C ⟨i.val+1,h⟩ j.val)) ≃
      OutGroup (owner C) (size C) i.val :=
  Equiv.ofBijective
    (fun t => ⟨⟨⟨i.val+1,h⟩,⟨t.1.val,t.2⟩⟩,rfl,t.1.property⟩) (by
    constructor
    · rintro ⟨j,x⟩ ⟨l,y⟩ H
      have H₀ := (Sigma.mk.inj_iff.mp (congrArg Subtype.val H)).2.eq
      have hj : j.val=l.val := congrArg Sigma.fst H₀
      have he : j=l := Subtype.ext hj
      subst l
      have H₁ : x=y := (Sigma.mk.inj_iff.mp H₀).2.eq
      subst y
      rfl
    · rintro ⟨⟨j,⟨l,t⟩⟩,hj,hl⟩
      have he : j=(⟨i.val+1,h⟩ : Fin s) := Fin.ext hj
      subst j
      exact ⟨⟨⟨l,hl⟩,t⟩,rfl⟩)

theorem own_counts (C : Counts s) (i : Fin s) :
    k (owner C) (size C) i.val=marks C i ∧
      Sin (owner C) (size C) i.val=incoming C i := by
  classical
  let e := ownEquiv C i
  constructor
  · unfold k
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    rw [← e.sum_comp (fun t => size C t.val)]
    calc
      _ = ∑ t : Block C i, (t.1.val + 1) := by
        apply Finset.sum_congr rfl
        intro t _
        rfl
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp [marks, Nat.mul_comm]
  · unfold Sin
    rw [← e.sum_comp (fun t => size C t.val*(size C t.val-1))]
    change (∑ t : Block C i,(t.1.val+1)*(t.1.val+1-1))=_
    rw [Fintype.sum_sigma]
    simp [incoming,mul_comm]

theorem out_counts (C : Counts s) (i : Fin s) :
    B (owner C) (size C) i.val=nextSize C i ∧
      Sout (owner C) (size C) i.val=nextCarry C i := by
  classical
  by_cases hi : i.val+1 < s
  · let e := outEquiv C i hi
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
      rw [← e.sum_comp (fun t => size C t.val)]
      calc
        _ = ∑ t : (Σ j : Large, Fin (C ⟨i.val+1,hi⟩ j.val)), (t.1.val.val + 1) := by
          apply Finset.sum_congr rfl
          intro t _
          rfl
        _ = _ := by
          rw [Fintype.sum_sigma]
          simp only [nextSize, dif_pos hi, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          apply Finset.sum_congr rfl
          intro j _
          exact Nat.mul_comm _ _
    · unfold Sout
      rw [← e.sum_comp (fun t => size C t.val*(size C t.val-1))]
      change (∑ t : (Σ j : Large,Fin (C ⟨i.val+1,hi⟩ j.val)),
        (t.1.val.val+1)*(t.1.val.val+1-1))=_
      rw [Fintype.sum_sigma]
      simp only [nextCarry, dif_pos hi, Nat.add_sub_cancel, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact Nat.mul_comm _ _
  · let : IsEmpty (OutGroup (owner C) (size C) i.val) :=
      ⟨fun j => by
        have hj := j.val.1.isLt
        have H : j.val.1.val=i.val+1 := j.property.1
        omega⟩
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp [nextSize,hi]
    · simp [Sout,nextCarry,hi]

theorem total_count (C : Counts s) :
    Nat.card (Points (size C))=∑ i,marks C i := by
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ t : Block C i, (t.1.val + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp [marks, Nat.mul_comm]

def inBound (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  ∀ j : Fin 6,0 < C i j → j.val+1 ≤ G

def outBound (C : Counts s) (i : Fin s) (G : ℕ) : Prop :=
  if h : i.val+1 < s then ∀ j : Large,0 < C ⟨i.val+1,h⟩ j.val → j.val.val+1 ≤ G
  else True

theorem own_bound (C : Counts s) (i : Fin s) (G : ℕ) (h : inBound C i G)
    (j : OwnGroup (owner C) i.val) : size C j.val ≤ G := by
  rcases j with ⟨⟨b,⟨l,t⟩⟩,hb⟩
  have he : b=i := Fin.ext hb
  subst b
  exact h l (Nat.zero_lt_of_lt t.isLt)

theorem out_bound (C : Counts s) (i : Fin s) (G : ℕ) (h : outBound C i G)
    (j : OutGroup (owner C) (size C) i.val) : size C j.val ≤ G := by
  rcases j with ⟨⟨b,⟨l,t⟩⟩,hb,hl⟩
  have hi : i.val+1 < s := by have H := b.isLt; change b.val=i.val+1 at hb; omega
  have he : b=(⟨i.val+1,hi⟩ : Fin s) := Fin.ext hb
  subst b
  unfold outBound at h
  rw [dif_pos hi] at h
  exact h ⟨l,hl⟩ (Nat.zero_lt_of_lt t.isLt)

/-- Finite structured-rank chart test. Fin (H+1) ranges exactly over
all possible ranks; proof soundness below removes the finite indices. -/
def exactCost (k u G H E : ℕ) : Prop :=
  ∀ c x y z : Fin (H+1),c.val+x.val+y.val+z.val ≤ H → c.val ≤ k →
    (G=1 → c.val=0) →
    x.val ≤ k-c.val → x.val ≤ u → y.val ≤ k-c.val → y.val ≤ u →
    z.val ≤ u-x.val → z.val ≤ u-y.val →
    StructuredMinrankCover.cost k u G c.val x.val y.val z.val ≤ E

def closedCost (k u G H E : ℕ) : Prop :=
  1 ≤ G ∧ H ≤ k ∧ H ≤ 2*u ∧ 2*G-1 ≤ k-H ∧
    (H:ℤ)*((k:ℤ)+2*u)-(3*(H:ℤ)^2+3)/4 ≤ E

def numeric (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let n := marks C i
  let q := nextSize C i
  let r := expected (2*s) m
  let u := m-n
  let E := r-q-n
  n ≤ m ∧ q ≤ m ∧ inBound C i Gin ∧ outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+incoming C i ≤ n*(2*m-2)+nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-q ∨ closedCost n u Gin H E ∨ exactCost n u Gin H E)

instance (k u G H E : ℕ) : Decidable (exactCost k u G H E) := by
  unfold exactCost
  infer_instance

instance (k u G H E : ℕ) : Decidable (closedCost k u G H E) := by
  unfold closedCost
  infer_instance

instance (C : Counts s) (i : Fin s) (G : ℕ) : Decidable (inBound C i G) := by
  unfold inBound
  infer_instance

instance (C : Counts s) (i : Fin s) (G : ℕ) : Decidable (outBound C i G) := by
  unfold outBound
  split <;> infer_instance

instance (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ) :
    Decidable (numeric C m i Gin Gout H) := by
  unfold numeric
  infer_instance

theorem actual_gate (C : Counts s) (m : ℕ) (i : Fin s) (Gin Gout H : ℕ)
    (h : numeric C m i Gin Gout H) :
    Gate (owner C) (size C) (2*s) m i.val := by
  obtain ⟨hk,hs⟩ := own_counts C i
  obtain ⟨hb,ht⟩ := out_counts C i
  obtain ⟨hn,hq,hgin,hgout,hcarrier,hcarry,hpos,hmax,hneed,hg⟩ := h
  refine ⟨by rw [hk]; exact hn,by rw [hb]; exact hq,?_⟩
  refine ⟨Gin,Gout,H,own_bound C i Gin hgin,out_bound C i Gout hgout,?_,?_,hpos,hmax,hneed,?_⟩
  · rw [hk,hb]
    exact hcarrier
  · rw [hk,hs,ht]
    exact hcarry
  · rw [hk,hb]
    rcases hg with ha|hclosed|hexact
    · exact Or.inl ha
    · right
      intro c x y z hr hc _ hx hxu hy hyu hzx hzy
      obtain ⟨hG,hHk,hHu,hgap,hE⟩ := hclosed
      have HH := StructuredClosedBudget.cost_closed _ _ Gin H c x y z
        hG hHk hHu hgap hr hc hx hxu hy hyu hzx hzy
      exact_mod_cast HH.trans hE
    · right
      intro c x y z hr hc h0 hx hxu hy hyu hzx hzy
      exact hexact ⟨c,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
        hr hc h0 hx hxu hy hyu hzx hzy

/-- A compact arithmetic certificate proves the exact original
bounded-square statement by the actual group-label construction. -/
theorem bounded_of_numeric (C : Counts s) (m : ℕ)
    (Gin Gout H : Fin s → ℕ) (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : (∑ i,marks C i)=expected (2*s) m)
    (hg : ∀ i,numeric C m i (Gin i) (Gout i) (H i)) :
    BoundedSquare (2*s) m := by
  apply bounded_of_schedule (owner C) (size C) m ha hm
  · rw [total_count]
    exact hr
  · intro i
    exact actual_gate C m i (Gin i) (Gout i) (H i) (hg i)

def entry (rows : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (rows[i]?.getD #[])[j]?.getD 0

def counts (s : ℕ) (rows : Array (Array ℕ)) : Counts s :=
  fun i j => entry rows i.val j.val

def parameter (s j : ℕ) (rows : Array (Array ℕ)) : Fin s → ℕ :=
  fun i => entry rows i.val j

/-- Columns 0..5 are group multiplicities; 6,7,8 are Gin,Gout,H. -/
theorem bounded_of_rows (s m : ℕ) (rows : Array (Array ℕ))
    (ha : 8 ≤ 2*s) (hm : 2*s ≤ m)
    (hr : (∑ i,marks (counts s rows) i)=expected (2*s) m)
    (hg : ∀ i,numeric (counts s rows) m i
      (parameter s 6 rows i) (parameter s 7 rows i) (parameter s 8 rows i)) :
    BoundedSquare (2*s) m :=
  bounded_of_numeric (counts s rows) m (parameter s 6 rows)
    (parameter s 7 rows) (parameter s 8 rows) ha hm hr hg

#print axioms own_counts
#print axioms out_counts
#print axioms actual_gate
#print axioms bounded_of_rows

end ResearchVerification.Friedland.SquareH2.EvenCountSchedule
