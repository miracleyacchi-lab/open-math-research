import ResearchVerification.Friedland.SquareH2.EvenTailArithmetic
import ResearchVerification.Friedland.SquareH2.EvenScheduleRealization
import ResearchVerification.Friedland.SquareH2.StructuredClosedBudget

/-! Actual group identifiers for the uniform even tail. Each block
has its explicit number of two-point groups and singleton groups.
This constructs the original point tuple, rather than an independent
numerical assertion about the local matrices. -/

namespace ResearchVerification.Friedland.SquareH2.EvenTailSchedule

open ScheduleLabelRealization EvenScheduleRealization SquareWidthAnchors
open scoped BigOperators Classical
open EvenTailArithmetic

variable {d n : ℕ}

abbrev BlockGroups (d n i : ℕ) :=
  Fin (pairs d i) ⊕ Fin (marks d n i-2*pairs d i)

abbrev Groups (d n : ℕ) := Σ i : Fin (d+1),BlockGroups d n i.val

def b (t : Groups d n) : ℕ := t.1.val

def g (t : Groups d n) : ℕ := t.2.elim (fun _ => 2) (fun _ => 1)

theorem size_bound (t : Groups d n) : g t ≤ 2 := by
  rcases t with ⟨i,j|j⟩
  · exact le_rfl
  · exact Nat.le_succ 1

noncomputable def ownGroups (i : Fin (d+1)) :
    BlockGroups d n i.val ≃ OwnGroup (b (d:=d) (n:=n)) i.val :=
  Equiv.ofBijective (fun j => ⟨⟨i,j⟩,rfl⟩) (by
    constructor
    · intro x y H
      exact (Sigma.mk.inj_iff.mp (congrArg Subtype.val H)).2.eq
    · rintro ⟨⟨j,t⟩,hj⟩
      change j.val=i.val at hj
      have he : j=i := Fin.ext hj
      subst j
      exact ⟨t,rfl⟩)

/-- The local own-mark count and ordered equal-slope off-diagonal
count, computed on the same literal group IDs. -/
theorem own_counts (d n : ℕ) (h : Bounds d n) (i : Fin (d+1)) :
    k (b (d:=d) (n:=n)) g i.val=marks d n i.val ∧
      Sin (b (d:=d) (n:=n)) g i.val=2*pairs d i.val := by
  classical
  let e := ownGroups (n:=n) i
  have hfit := enough_marks d n i.val h (by have H := i.isLt; omega)
  constructor
  · unfold k
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    calc
      _ = ∑ t : BlockGroups d n i.val,g (e t).val :=
        (e.sum_comp (fun t => g t.val)).symm
      _ = ∑ t : BlockGroups d n i.val, g (⟨i,t⟩ : Groups d n) := by
        apply Finset.sum_congr rfl
        intro t _
        rfl
      _ = 2*pairs d i.val+(marks d n i.val-2*pairs d i.val) := by
        change (∑ t : Fin (pairs d i.val) ⊕ Fin (marks d n i.val-2*pairs d i.val),
          t.elim (fun _ => 2) (fun _ => 1)) = _
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        omega
      _ = _ := by omega
  · unfold Sin
    calc
      _ = ∑ t : BlockGroups d n i.val,g (e t).val*(g (e t).val-1) :=
        (e.sum_comp (fun t => g t.val*(g t.val-1))).symm
      _ = ∑ t : BlockGroups d n i.val,
          g (⟨i,t⟩ : Groups d n) * (g (⟨i,t⟩ : Groups d n)-1) := by
        apply Finset.sum_congr rfl
        intro t _
        rfl
      _ = _ := by
        change (∑ t : Fin (pairs d i.val) ⊕ Fin (marks d n i.val-2*pairs d i.val),
          t.elim (fun _ => 2) (fun _ => 1) *
            (t.elim (fun _ => 2) (fun _ => 1)-1)) = _
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        omega

noncomputable def nextGroups (i : Fin (d+1)) (hi : i.val < d) :
    Fin (pairs d (i.val+1)) ≃ OutGroup (b (d:=d) (n:=n)) g i.val :=
  Equiv.ofBijective
    (fun j => ⟨⟨⟨i.val+1,Nat.succ_lt_succ hi⟩,.inl j⟩,rfl,le_rfl⟩) (by
      constructor
      · intro x y H
        have H' := (Sigma.mk.inj_iff.mp (congrArg Subtype.val H)).2.eq
        exact Sum.inl.inj H'
      · rintro ⟨⟨j,t⟩,hj,hg⟩
        have he : j=(⟨i.val+1,Nat.succ_lt_succ hi⟩ : Fin (d+1)) := Fin.ext hj
        subst j
        rcases t with t|t
        · exact ⟨t,rfl⟩
        · change 2 ≤ 1 at hg
          omega)

theorem out_counts (d n : ℕ) (i : Fin (d+1)) :
    B (b (d:=d) (n:=n)) g i.val=out d i.val ∧
      Sout (b (d:=d) (n:=n)) g i.val=out d i.val := by
  classical
  by_cases hi : i.val < d
  · let e := nextGroups (n:=n) i hi
    have hg (t : Fin (pairs d (i.val+1))) : g (e t).val=2 := rfl
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp only [Nat.card_fin]
      calc
        _ = ∑ t : Fin (pairs d (i.val+1)),g (e t).val :=
          (e.sum_comp (fun t => g t.val)).symm
        _ = _ := by simp [hg,out,hi,mul_comm]
    · unfold Sout
      calc
        _ = ∑ t : Fin (pairs d (i.val+1)),g (e t).val*(g (e t).val-1) :=
          (e.sum_comp (fun t => g t.val*(g t.val-1))).symm
        _ = _ := by simp [hg,out,hi,mul_comm]
  · let : IsEmpty (OutGroup (b (d:=d) (n:=n)) g i.val) :=
      ⟨fun j => by
        have hj := j.val.1.isLt
        have H : j.val.1.val=i.val+1 := j.property.1
        omega⟩
    constructor
    · unfold B
      rw [Nat.card_sigma]
      simp [out,hi]
    · simp [Sout,out,hi]

theorem point_count (d n : ℕ) (h : Bounds d n) :
    Nat.card (Points (g (d:=d) (n:=n)))=expected (2*(d+1)) (n+d) := by
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fintype.sum_sigma]
  have hs (i : Fin (d+1)) :
      (∑ t : BlockGroups d n i.val,g (⟨i,t⟩ : Groups d n))=marks d n i.val := by
    have hp := enough_marks d n i.val h (by have H := i.isLt; omega)
    calc
      _ = 2*pairs d i.val+(marks d n i.val-2*pairs d i.val) := by
        simp [g,Fintype.sum_sum_type,mul_comm]
      _ = _ := by omega
  simp_rw [hs]
  rw [sum_marks,expected_eq d n h]

/-- Every local arithmetic condition of the actual grouped schedule.
H=2 is enough for all groups of size two, including the final block. -/
theorem gate (d n : ℕ) (h : Bounds d n) (i : Fin (d+1)) :
    Gate (b (d:=d) (n:=n)) g (2*(d+1)) (n+d) i.val := by
  obtain ⟨hk,hsin⟩ := own_counts d n h i
  obtain ⟨hB,hsout⟩ := out_counts d n i
  obtain ⟨hkm,hBm,hk5,hu1,hud,hE,hcarrier⟩ := budget d n i.val h
  refine ⟨by rw [hk]; exact hkm,by rw [hB]; exact hBm,?_⟩
  refine ⟨2,2,2,fun j => size_bound j.val,fun j => size_bound j.val,?_,?_,by decide,?_,by decide,Or.inr ?_⟩
  · rw [hk,hB]
    exact hcarrier
  · rw [hk,hsin,hsout]
    exact carry d n i.val h (by have H := i.isLt; omega)
  · have H := h.axis
    omega
  · rw [hk,hB]
    intro c x y z hr hc _ hx hxu hy hyu hzx hzy
    let k' := marks d n i.val
    let u := n+d-k'
    let E := expected (2*(d+1)) (n+d)-out d i.val-k'
    have hku : k'+u=n+d := by dsimp [u,k']; omega
    have hEU : 2*(k'+2*u) ≤ E := by
      change 2*(n+d+d) ≤ E at hE
      change u ≤ d at hud
      omega
    have H := StructuredClosedBudget.cost_closed k' u 2 2 c x y z
      (by decide) (by dsimp [k']; omega) (by dsimp [u,k']; omega)
      (by dsimp [k']; omega) hr hc hx hxu hy hyu hzx hzy
    have HE : (2:ℤ)*((k':ℤ)+2*u) ≤ E := by exact_mod_cast hEU
    have H' : (StructuredMinrankCover.cost k' u 2 c x y z : ℤ) ≤ E := by
      norm_num at H
      omega
    exact_mod_cast H'

/-- Literal bounded integer witness at the original rank for all
even first dimensions >=8 and sufficiently large square widths.
This theorem depends on the actual grouped local detector. -/
theorem bounded_tail (d n : ℕ) (h : Bounds d n) :
    BoundedSquare (2*(d+1)) (n+d) := by
  apply bounded_of_schedule (s:=d+1) (b (d:=d) (n:=n)) g (n+d)
  · have H := h.axis
    omega
  · have H := h.pack
    omega
  · exact point_count d n h
  · exact gate d n h

theorem bounded_paper_tail (d m : ℕ) (hd : 3 ≤ d)
    (hm : 4*d^3+4*d^2+4*d+10 ≤ m) :
    BoundedSquare (2*(d+1)) m := by
  have hdm : d ≤ m := by omega
  obtain ⟨n,rfl⟩ : ∃ n : ℕ,m=n+d := ⟨m-d,(Nat.sub_add_cancel hdm).symm⟩
  exact bounded_tail d n (bounds_of_paper d n hd hm)

#print axioms own_counts
#print axioms out_counts
#print axioms point_count
#print axioms gate
#print axioms bounded_paper_tail

end ResearchVerification.Friedland.SquareH2.EvenTailSchedule
