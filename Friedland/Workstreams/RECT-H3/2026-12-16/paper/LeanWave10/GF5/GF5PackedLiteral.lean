import GF5FactoredData
import Packed5Sound

/-! Kernel row checks that identify serialized factors with the literal
radial, arm, complement and donor maps. These checks only evaluate
bounded Nat entries; they do not unfold large finite matrix expressions. -/
namespace RectangularH3.GF5
open Packed5 Matrix

abbrev PTree := Packed5.Tree

def compareRow (C : PTree) (f : Nat → Nat → Nat) (n i : Nat) : Bool :=
  verifyRange (fun j => f i j % 5 == entry C i j % 5) n

def compareBlock (C : PTree) (f : Nat → Nat → Nat) (n start count : Nat) : Bool :=
  verifyRange (fun i => compareRow C f n (start+i)) count

theorem checkedCompareBlock {C : PTree} {f : Nat → Nat → Nat} {n start count : Nat}
    (h : compareBlock C f n start count = true) {i : Nat} (h₁ : start ≤ i)
    (h₂ : i < start+count) : compareRow C f n i = true := by
  have he := verifyRange_at (P := fun j => compareRow C f n (start+j)) h
    (i := i-start) (by omega)
  rwa [Nat.add_sub_of_le h₁] at he

theorem compare_eq {m n : ℕ} (M : Mat m n) (C : PTree) (f : Nat → Nat → Nat)
    (hm : ∀ i j, M i j = (f i.val j.val : F))
    (hf : ∀ i : Fin m, compareRow C f n i.val = true) : M = matrix C m n := by
  ext i j
  rw [hm]
  change (f i.val j.val : F) = (entry C i.val j.val : F)
  rw [← ZMod.natCast_mod _ 5,eq_of_beq
    (verifyRange_at (P := fun l => f i.val l % 5 == entry C i.val l % 5)
    (hf i) j.isLt),ZMod.natCast_mod]

def radialNat (X Y : PTree) (b i t : Nat) : Nat :=
  entry X t (i/b) * entry Y t (i%b)

theorem packed_radial {a b r : ℕ} (X Y C : PTree)
    (h : ∀ i : Fin (a*b), compareRow C (radialNat X Y b) r i = true) :
    radial (matrix X r a) (matrix Y r b) = matrix C (a*b) r := by
  apply compare_eq _ C (radialNat X Y b) ?_ h
  intro i j
  change (entry X j.val (i.val/b) : F) * (entry Y j.val (i.val%b) : F) =
    (radialNat X Y b i.val j.val : F)
  rw [radialNat,Nat.cast_mul]

def armNat (X Y : PTree) (a b t i l : Nat) : Nat :=
  if l<a then (if l=i/b then entry Y t (i%b) else 0)
  else (if l-a=i%b then entry X t (i/b) else 0)

theorem packed_arm {a b r : ℕ} (X Y C : PTree) (t : Fin r)
    (h : ∀ i : Fin (a*b), compareRow C (armNat X Y a b t) (a+b) i = true) :
    arm (matrix X r a) (matrix Y r b) t = matrix C (a*b) (a+b) := by
  apply compare_eq _ C (armNat X Y a b t) ?_ h
  intro i j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).surjective j
  rcases j with j|j
  · have hj : j.val < a := j.isLt
    simp only [arm,Matrix.of_apply,Equiv.symm_apply_apply,Sum.elim_inl,armNat,matrix]
    change (if j=i.divNat then (entry Y t.val (i.val%b) : F) else 0) =
      (armNat X Y a b t.val i.val j.val : F)
    simp [armNat,hj,← Fin.val_inj]
  · have hj : ¬ a+j.val < a := by omega
    simp only [arm,Matrix.of_apply,Equiv.symm_apply_apply,Sum.elim_inr,armNat,matrix]
    change (if j=i.modNat then (entry X t.val (i.val/b) : F) else 0) =
      (armNat X Y a b t.val i.val (a+j.val) : F)
    simp [armNat,hj,← Fin.val_inj]

def flatNat (A S : PTree) (n i j : Nat) : Nat :=
  if j<n then entry A i j else entry S i (j-n)

theorem packed_flat {m n k : ℕ} (A S C : PTree)
    (h : ∀ i : Fin m, compareRow C (flatNat A S n) (n+k) i = true) :
    flatCols (matrix A m n) (matrix S m k) = matrix C m (n+k) := by
  apply compare_eq _ C (flatNat A S n) ?_ h
  intro i j
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)).surjective j
  rcases j with j|j
  · have hj := j.isLt
    simp [flatCols,flatNat,matrix,hj]
  · have hj : ¬ n+j.val<n := by omega
    simp [flatCols,flatNat,matrix,hj]

def donorNat (Z : PTree) (H G : Nat → PTree) (a b c e i j : Nat) : Nat :=
  let w := entry Z (j/(a+b)) (i/2)
  if w=0 then 0 else
    w * dots (H (i/2)) (G (c+j/(a+b))) (i%2) (j%(a+b)) e

theorem packed_donor {a b c d e : ℕ} (Z C : PTree) (H G : Nat → PTree)
    (h : ∀ i : Fin (c*2), compareRow C (donorNat Z H G a b c e) (d*(a+b)) i = true) :
    donor (matrix Z d c) (fun k => matrix (H k.val) 2 e)
      (fun t => matrix (G t.val) e (a+b)) finSumFinEquiv = matrix C (c*2) (d*(a+b)) := by
  apply compare_eq _ C (donorNat Z H G a b c e) ?_ h
  intro i j
  simp only [donor,Matrix.of_apply,Matrix.mul_apply,matrix]
  change (entry Z (j.val/(a+b)) (i.val/2) : F) *
    (∑ t : Fin e, (entry (H (i.val/2)) (i.val%2) t.val : F) *
      (entry (G (c+j.val/(a+b))) t.val (j.val%(a+b)) : F)) =
    (donorNat Z H G a b c e i.val j.val : F)
  rw [← dots_cast]
  by_cases hz : entry Z (j.val/(a+b)) (i.val/2) = 0
  · simp [donorNat,hz]
  · simp [donorNat,hz,Nat.cast_mul]

def oneNat (i j : Nat) : Nat := if i=j then 1 else 0

theorem packed_one {n : ℕ} (I : PTree)
    (h : ∀ i : Fin n, compareRow I oneNat n i = true) : matrix I n n = 1 := by
  symm
  apply compare_eq _ I oneNat ?_ h
  intro i j
  rw [Matrix.one_apply]
  by_cases h' : i=j
  · subst j
    simp [oneNat]
  · have he : i.val ≠ j.val := fun h => h' (Fin.ext h)
    simp [oneNat,h',he]

#print axioms packed_radial
#print axioms packed_arm
#print axioms packed_flat
#print axioms packed_donor
end RectangularH3.GF5
