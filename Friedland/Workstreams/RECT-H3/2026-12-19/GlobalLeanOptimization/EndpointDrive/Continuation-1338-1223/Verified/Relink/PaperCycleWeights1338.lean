import PaperCycleFactors1338
namespace RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Classical
noncomputable section

def cycleHeight1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) (j : Fin l) : ℕ :=
  ∑ i : {i // cycleRep1338 p i=j},d i.val

def cycleScale1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) (j : Fin l) : ℂ :=
  -((((j.val+1 : ℕ) : ℂ)^(cycleHeight1338 p d j))⁻¹)

def cycleSign1338 {l : ℕ} (p : Perm (Fin l)) (j : Fin l) : ℂ :=
  ((Equiv.Perm.sign (cycleBlockPerm1338 p j) : ℤ) : ℂ)

def cycleWeight1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) (i : Fin l) : ℂ :=
  if cycleRep1338 p i=i then cycleScale1338 p d i / cycleSign1338 p i else 1

theorem cycleSign_ne_zero1338 {l : ℕ} (p : Perm (Fin l)) (j : Fin l) :
    cycleSign1338 p j≠0 := by
  unfold cycleSign1338
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (cycleBlockPerm1338 p j)))

theorem cycleScale_ne_zero1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) (j : Fin l) :
    cycleScale1338 p d j≠0 := by
  unfold cycleScale1338
  have hn : ((j.val+1 : ℕ):ℂ)≠0 := by exact_mod_cast (show j.val+1≠0 by omega)
  exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hn))

theorem cycleWeight_ne_zero1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) (i : Fin l) :
    cycleWeight1338 p d i≠0 := by
  unfold cycleWeight1338
  split
  · exact div_ne_zero (cycleScale_ne_zero1338 p d i) (cycleSign_ne_zero1338 p i)
  · exact one_ne_zero

theorem cycleRep_idem1338 {l : ℕ} (p : Perm (Fin l)) (i : Fin l) :
    cycleRep1338 p (cycleRep1338 p i)=cycleRep1338 p i := by
  exact (cycleRep_eq_iff1338 p _ _).mpr (cycleRep_mem1338 p i).symm

theorem cycleHeight_positive1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ i,0<d i) {j : Fin l}
    (hj : j∈Finset.univ.image (cycleRep1338 p)) :
    0<cycleHeight1338 p d j := by
  classical
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hj
  let i' : {i // cycleRep1338 p i=j} := ⟨i,hi⟩
  have h : d i≤cycleHeight1338 p d j := by
    unfold cycleHeight1338
    exact Finset.single_le_sum (fun x _=>Nat.zero_le (d x.val)) (Finset.mem_univ i')
  exact lt_of_lt_of_le (hd i) h

theorem cycleHeight_sum1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) :
    (∑ j ∈ Finset.univ.image (cycleRep1338 p),cycleHeight1338 p d j)=∑ i,d i := by
  classical
  calc
    _=∑ j,cycleHeight1338 p d j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have : IsEmpty {i // cycleRep1338 p i=j} :=
        ⟨fun x=>hj (Finset.mem_image.mpr ⟨x.val,Finset.mem_univ _,x.property⟩)⟩
      simp [cycleHeight1338]
    _=_ := Fintype.sum_fiberwise (cycleRep1338 p) d

/-- Prescribe the binomial coefficient on every actual cyclic component by
putting the corresponding weight at its own representative, never at a
new coordinate. -/
theorem cycleWeight_prod1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    {j : Fin l} (hj : j∈Finset.univ.image (cycleRep1338 p)) :
    cycleSign1338 p j*(∏ i : {i // cycleRep1338 p i=j},cycleWeight1338 p d i.val)=
      cycleScale1338 p d j := by
  classical
  obtain ⟨x,_,hx⟩:=Finset.mem_image.mp hj
  have hrep : cycleRep1338 p j=j := by rw [←hx,cycleRep_idem1338]
  let ji : {i // cycleRep1338 p i=j} := ⟨j,hrep⟩
  rw [Finset.prod_eq_single ji]
  · change cycleSign1338 p j*cycleWeight1338 p d j=_
    rw [cycleWeight1338,if_pos hrep]
    field_simp [cycleSign_ne_zero1338 p j]
  · intro i _ hi
    have hn : cycleRep1338 p i.val≠i.val := by
      intro h
      apply hi
      apply Subtype.ext
      exact h.symm.trans i.property
    simp [cycleWeight1338,hn]
  · intro hn
    exact (hn (Finset.mem_univ ji)).elim

#print axioms cycleWeight_prod1338
#print axioms cycleHeight_sum1338
end
end RectangularH3.EvenDivisor
