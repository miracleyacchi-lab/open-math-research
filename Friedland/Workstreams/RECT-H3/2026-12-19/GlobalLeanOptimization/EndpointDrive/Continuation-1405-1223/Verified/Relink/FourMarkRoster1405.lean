import FourCyclicSchedule1338
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
namespace RectangularH3.Four.V24
open scoped BigOperators

/-- The exact ordered row/mark locations of §6.14 in one original m-list.
An interval of width zero still has its mark (and has no physical row). -/
abbrev PaperRows1405 (e D:ℕ) (W:Fin D→ℕ) := Fin e ⊕ (Sigma fun j:Fin D=>Fin (W j))
def paperOffset1405 {D:ℕ} (e:ℕ) (W:Fin D→ℕ) (j:Fin D) : ℕ :=
  e+∑ i ∈ Finset.Iio j,(W i+1)
def paperMarkNat1405 {D:ℕ} (e:ℕ) (W:Fin D→ℕ) (j:Fin D) : ℕ :=
  paperOffset1405 e W j+W j
def paperRowNat1405 {e D:ℕ} (W:Fin D→ℕ) : PaperRows1405 e D W → ℕ
  | .inl i=>i.val
  | .inr ⟨j,s⟩=>paperOffset1405 e W j+s.val

theorem paper_mark_before1405 {D e:ℕ} (W:Fin D→ℕ) {i j:Fin D} (hij:i<j) :
    paperMarkNat1405 e W i<paperOffset1405 e W j := by
  classical
  have hsub : insert i (Finset.Iio i)⊆Finset.Iio j := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl|hx
    · exact Finset.mem_Iio.mpr hij
    · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hx).trans hij)
  have h:=Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun i:Fin D=>W i+1) (by intro x _ _;omega)
  rw [Finset.sum_insert (by simp)] at h
  unfold paperMarkNat1405 paperOffset1405
  omega

theorem paper_mark_bound1405 {D e m:ℕ} (W:Fin D→ℕ)
    (hm:e+(∑ i,W i)+D=m) (j:Fin D) : paperMarkNat1405 e W j<m := by
  classical
  have h:=Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert j (Finset.Iio j)))
    (f:=fun i:Fin D=>W i+1) (by intro x _ _;omega)
  have hsall : (∑ i:Fin D,(W i+1))=(∑ i,W i)+D := by simp [Finset.sum_add_distrib]
  rw [Finset.sum_insert (by simp),hsall] at h
  unfold paperMarkNat1405 paperOffset1405
  omega

theorem paper_offset_ge1405 {D e:ℕ} (W:Fin D→ℕ) (j:Fin D) :
    e≤paperOffset1405 e W j := by unfold paperOffset1405;omega

theorem paper_row_bound1405 {e D m:ℕ} (W:Fin D→ℕ)
    (hm:e+(∑ i,W i)+D=m) (x:PaperRows1405 e D W) : paperRowNat1405 W x<m := by
  cases x with
  | inl x => have:=x.isLt;change x.val<m;omega
  | inr x => obtain ⟨j,s⟩:=x
             have h:=paper_mark_bound1405 W hm j
             have hs:=s.isLt
             change paperOffset1405 e W j+s.val<m
             unfold paperMarkNat1405 at h
             omega

theorem paper_mark_nat_inj1405 {D e:ℕ} (W:Fin D→ℕ) :
    Function.Injective (paperMarkNat1405 e W) := by
  intro i j hh
  rcases lt_trichotomy i j with h|h|h
  · have h1:=paper_mark_before1405 (e:=e) W h
    have h2:paperOffset1405 e W j≤paperMarkNat1405 e W j:=by unfold paperMarkNat1405;omega
    omega
  · exact h
  · have h1:=paper_mark_before1405 (e:=e) W h
    have h2:paperOffset1405 e W i≤paperMarkNat1405 e W i:=by unfold paperMarkNat1405;omega
    omega

theorem paper_row_nat_inj1405 {D e:ℕ} (W:Fin D→ℕ) :
    Function.Injective (paperRowNat1405 (e:=e) W) := by
  intro x y hxy
  rcases x with x|⟨i,s⟩ <;> rcases y with y|⟨j,t⟩
  · have h:x.val=y.val:=hxy
    exact congrArg Sum.inl (Fin.ext h)
  · have hx:=x.isLt
    have hy:=paper_offset_ge1405 (e:=e) W j
    change x.val=paperOffset1405 e W j+t.val at hxy
    omega
  · have hy:=y.isLt
    have hx:=paper_offset_ge1405 (e:=e) W i
    change paperOffset1405 e W i+s.val=y.val at hxy
    omega
  · change paperOffset1405 e W i+s.val=paperOffset1405 e W j+t.val at hxy
    rcases lt_trichotomy i j with hij|hij|hij
    · have h:=paper_mark_before1405 (e:=e) W hij
      have hs:=s.isLt
      unfold paperMarkNat1405 at h
      omega
    · subst j
      have hv:s.val=t.val:=by omega
      have hh:s=t:=Fin.ext hv
      subst t
      rfl
    · have h:=paper_mark_before1405 (e:=e) W hij
      have ht:=t.isLt
      unfold paperMarkNat1405 at h
      omega

theorem paper_row_mark_disjoint1405 {D e:ℕ} (W:Fin D→ℕ)
    (x:PaperRows1405 e D W) (j:Fin D) : paperRowNat1405 W x≠paperMarkNat1405 e W j := by
  intro h
  rcases x with x|⟨i,s⟩
  · have hx:=x.isLt
    have hj:=paper_offset_ge1405 (e:=e) W j
    change x.val=paperOffset1405 e W j+W j at h
    omega
  · change paperOffset1405 e W i+s.val=paperOffset1405 e W j+W j at h
    have hs:=s.isLt
    rcases lt_trichotomy i j with hij|hij|hij
    · have hh:=paper_mark_before1405 (e:=e) W hij
      unfold paperMarkNat1405 at hh
      omega
    · subst j;omega
    · have hh:=paper_mark_before1405 (e:=e) W hij
      unfold paperMarkNat1405 at hh
      omega

/-- Use the original Fin m exponent positions as embeddings, with the
first e rows and each labelled marked block jointly accounted only once. -/
theorem paper_mark_roster1405 {e D m:ℕ} (W:Fin D→ℕ)
    (hm:e+(∑ i,W i)+D=m) :
    ∃ row:PaperRows1405 e D W↪Fin m, ∃mark:Fin D↪Fin m,
      (∀x,(row x).val=paperRowNat1405 W x) ∧
      (∀j,(mark j).val=paperMarkNat1405 e W j) ∧ ∀x j,row x≠mark j := by
  let row:PaperRows1405 e D W↪Fin m:=
    ⟨fun x=>⟨paperRowNat1405 W x,paper_row_bound1405 W hm x⟩,
      fun x y h=>paper_row_nat_inj1405 W (congrArg Fin.val h)⟩
  let mark:Fin D↪Fin m:=
    ⟨fun j=>⟨paperMarkNat1405 e W j,paper_mark_bound1405 W hm j⟩,
      fun i j h=>paper_mark_nat_inj1405 W (congrArg Fin.val h)⟩
  exact ⟨row,mark,fun _=>rfl,fun _=>rfl,fun x j h=>paper_row_mark_disjoint1405 W x j (congrArg Fin.val h)⟩

#print axioms paper_mark_roster1405
end RectangularH3.Four.V24
