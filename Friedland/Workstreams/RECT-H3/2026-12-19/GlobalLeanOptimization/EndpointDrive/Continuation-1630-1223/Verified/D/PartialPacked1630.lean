-- DRAFT, not Lean-checked in the rolled-back workspace.
-- This checks the actual partial tangent B, not a GridSpan with extra marks.
import PartialPencilGlue1630
import ShortPaperPackedDigit1520

namespace RectangularH3.ShortPaper1630
open MvPolynomial RectangularH3.ShortPaper1520
open Packed5

open scoped BigOperators
noncomputable section

def factor127 (X : Tree) (t i : ℕ) : ℕ := (X.at t >>> (7*i)) % 127

def delta127 (row l : ℕ) : ℕ := if row=l then 1 else 0

def rowId (a b t : ℕ) : Row a b t ≃ Fin (a*(b*t)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- Exact numeric column order used in preparePaper62021Partial1630.py:
p(a+b) owner arms followed by r*t ordinary last arms. -/
def partialColId (a b t r p : ℕ) : Col a b t r p ≃ Fin (p*(a+b)+r*t) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

/-- Three types of genuine residue coefficients. Owner z is indexed by the
owner roster, not by every global pair. -/
def coeffLeft {b t r p : ℕ} (s : Fin p ↪ Fin r)
    (Y Z : Tree) (j : Fin b) (k : Fin t) (u : Fin p) : ℕ :=
  (factor127 Y (s u) j * factor127 Z u k)%127

def coeffMiddle {a t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Z : Tree) (i : Fin a) (k : Fin t) (u : Fin p) : ℕ :=
  (factor127 X (s u) i * factor127 Z u k)%127

def coeffRight {a b r : ℕ} (X Y : Tree)
    (i : Fin a) (j : Fin b) (u : Fin r) : ℕ :=
  (factor127 X u i * factor127 Y u j)%127

def partWeighted {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z : Tree) (i : Fin a) (j : Fin b) (k : Fin t) (w : ℕ→ℕ) : ℕ :=
    (∑ u : Fin p,
      (coeffLeft s Y Z j k u * w (partialColId a b t r p (.inl (u,.inl i))) +
      coeffMiddle s X Z i k u * w (partialColId a b t r p (.inl (u,.inr j))))) +
    ∑ u : Fin r, coeffRight X Y i j u * w (partialColId a b t r p (.inr (u,k)))

def partCoeffSum {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z : Tree) (i : Fin a) (j : Fin b) (k : Fin t) : ℕ :=
  (∑ u : Fin p, (coeffLeft s Y Z j k u + coeffMiddle s X Z i k u)) +
  ∑ u : Fin r, coeffRight X Y i j u

def partWide {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin t) : ℕ :=
  partWeighted s X Y Z i j k W.at

def partDigit {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin t) (l : ℕ) : ℕ :=
  partWeighted s X Y Z i j k (fun q => wordDigit (W.at q) l)

def checkPartCoeff (a b t r p : ℕ) (s : Fin p ↪ Fin r)
    (X Y Z : Tree) (u : Fin (a*(b*t))) : Bool :=
  let q := (rowId a b t).symm u
  decide (partCoeffSum s X Y Z q.1 q.2.1 q.2.2 < 8257)

def checkPartRow (a b t r p : ℕ) (s : Fin p ↪ Fin r)
    (X Y Z W Q : Tree) (u : Fin (a*(b*t))) : Bool :=
  let q := (rowId a b t).symm u
  partWide s X Y Z W q.1 q.2.1 q.2.2 ==
    radix^u.val+127*Q.at u

private theorem part_digit_bound {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin t) (l : ℕ)
    (hl:l<a*(b*t))
    (hW : ∀ q : Fin (p*(a+b)+r*t),goodWord (a*(b*t)) 127 (W.at q))
    (hCoeff : partCoeffSum s X Y Z i j k < 8257) :
    partDigit s X Y Z W i j k l < radix := by
  have he (q : Fin (p*(a+b)+r*t)) : wordDigit (W.at q) l ≤ 127 :=
    good_digit_le (by decide) (hW q) hl
  have hle : partDigit s X Y Z W i j k l ≤
      127*partCoeffSum s X Y Z i j k := by
    unfold partDigit partWeighted partCoeffSum
    simp only [Nat.mul_add,Finset.mul_sum]
    apply Nat.add_le_add
    · apply Finset.sum_le_sum
      intro u _
      have h1 := Nat.mul_le_mul_left (coeffLeft s Y Z j k u)
        (he (partialColId a b t r p (.inl (u,.inl i))))
      have h2 := Nat.mul_le_mul_left (coeffMiddle s X Z i k u)
        (he (partialColId a b t r p (.inl (u,.inr j))))
      simp only [Nat.mul_comm 127]
      omega
    · apply Finset.sum_le_sum
      intro u _
      have h := Nat.mul_le_mul_left (coeffRight X Y i j u)
        (he (partialColId a b t r p (.inr (u,k))))
      simpa only [Nat.mul_comm 127] using h
  unfold radix
  omega

private theorem part_pack_sum {ι : Type} (s : Finset ι) (g : ι → ℕ → ℕ) (n : ℕ) :
    pack radix n (fun j => ∑ t ∈ s, g t j) = ∑ t ∈ s, pack radix n (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pack_const_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, pack_add, ih]

private theorem part_wide_eq {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W : Tree) (i : Fin a) (j : Fin b) (k : Fin t)
    (hW : ∀ q : Fin (p*(a+b)+r*t), goodWord (a*(b*t)) 127 (W.at q)) :
    partWide s X Y Z W i j k =
      pack radix (a*(b*t)) (partDigit s X Y Z W i j k) := by
  unfold partWide partDigit partWeighted
  rw [pack_add, part_pack_sum, part_pack_sum]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro u _
    simp only [pack_add,pack_mul,
      pack_decode (hW (partialColId a b t r p (.inl (u,.inl i)))).2,
      pack_decode (hW (partialColId a b t r p (.inl (u,.inr j)))).2]
  · apply Finset.sum_congr rfl
    intro u _
    simp only [pack_mul,
      pack_decode (hW (partialColId a b t r p (.inr (u,k)))).2]

private theorem part_pack_delta (n s : ℕ) (hs : s<n) :
    pack radix n (delta127 s)=radix^s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases s with
    | zero => simp [pack,delta127,pack_const_zero]
    | succ s =>
      have he : (fun j=>delta127 (s+1) (j+1))=delta127 s := by
        funext j
        simp [delta127]
      rw [pack,he,ih s (by omega),pow_succ]
      simp [delta127,Nat.mul_comm]

private theorem part_digit_mod {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W Q : Tree) (i : Fin a) (j : Fin b) (k : Fin t) (l : Fin (a*(b*t)))
    (hW : ∀ q : Fin (p*(a+b)+r*t), goodWord (a*(b*t)) 127 (W.at q))
    (hQ : ∀ u : Fin (a*(b*t)),goodWord (a*(b*t)) 8191 (Q.at u))
    (hCoeff : partCoeffSum s X Y Z i j k < 8257)
    (h : checkPartRow a b t r p s X Y Z W Q (rowId a b t (i,j,k)) = true) :
    partDigit s X Y Z W i j k l % 127 = if (rowId a b t (i,j,k)).val=l.val then 1 else 0 := by
  let u:=rowId a b t (i,j,k)
  have hp := eq_of_beq h
  change (let q := (rowId a b t).symm (rowId a b t (i,j,k))
    partWide s X Y Z W q.1 q.2.1 q.2.2 =
      radix^u.val+127*Q.at u) at hp
  simp only [Equiv.symm_apply_apply] at hp
  rw [part_wide_eq s X Y Z W i j k hW] at hp
  rw [←part_pack_delta (a*(b*t)) u u.isLt, ←pack_decode (hQ u).2, ←pack_mul, ←pack_add] at hp
  have hh := pack_inj_bounded (by decide : 0 < radix)
    (fun z hz => part_digit_bound s X Y Z W i j k z hz hW hCoeff)
    (fun z hz => show delta127 u z + 127*wordDigit (Q.at u) z < radix by
      have hd := good_digit_le (by decide) (hQ u) hz
      unfold delta127 radix
      split <;> omega)
    hp l l.isLt
  rw [hh]
  unfold delta127
  split <;> omega

/-- The actual polynomial matrix can be read in any semiring.  No hidden
division or quotient basis is used in the local partial witness. -/
def valueMatrix {a b t r p : ℕ} {F : Type*} [Semiring F] (s : Fin p ↪ Fin r)
    (x : Fin r→Fin a→F) (y : Fin r→Fin b→F) (z : Fin p→Fin t→F) :
    Matrix (Row a b t) (Col a b t r p) F
  | (i,j,k), .inl (u,.inl i') => if i=i' then y (s u) j*z u k else 0
  | (i,j,k), .inl (u,.inr j') => if j=j' then x (s u) i*z u k else 0
  | (i,j,k), .inr (u,k') => if k=k' then x u i*y u j else 0

private theorem valueMatrix_action {a b t r p : ℕ} {F : Type*} [Semiring F]
    (s : Fin p ↪ Fin r)
    (x : Fin r→Fin a→F) (y : Fin r→Fin b→F) (z : Fin p→Fin t→F)
    (w : Col a b t r p→F) (i : Fin a) (j : Fin b) (k : Fin t) :
    (valueMatrix s x y z).mulVec w (i,j,k) =
      (∑ u : Fin p, (y (s u) j*z u k*w (.inl (u,.inl i))+
                    x (s u) i*z u k*w (.inl (u,.inr j))))+
      ∑ u : Fin r, x u i*y u j*w (.inr (u,k)) := by
  classical
  simp [Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,
    Fintype.sum_prod_type,valueMatrix,ite_mul]

/-- Crucial stronger output than the old grid_of_sparse127_actual:
the actual (fixed-v) partial matrix over ℂ is surjective. All data are
checked with the same integer decoder and exact mod-127 transfer. -/
theorem partial_surj_of_packed127_1630 {a b t r p : ℕ} (s : Fin p ↪ Fin r)
    (X Y Z W Q : Tree)
    (hW : ∀ q : Fin (p*(a+b)+r*t),goodWord (a*(b*t)) 127 (W.at q))
    (hQ : ∀ u : Fin (a*(b*t)),goodWord (a*(b*t)) 8191 (Q.at u))
    (hCoeff : ∀ u : Fin (a*(b*t)),checkPartCoeff a b t r p s X Y Z u=true)
    (hRows : ∀ u : Fin (a*(b*t)),checkPartRow a b t r p s X Y Z W Q u=true) :
    ∃ raw : Var a b r→ℂ,
      Function.Surjective
        ((partialMatrix (t:=t) s (fun u k => (factor127 Z u k:ℂ))).map (eval raw)).mulVec := by
  let _ : Fact (1 < (127 : ℕ)) := ⟨by decide⟩
  let x : Fin r→Fin a→ZMod 127 := fun u i => factor127 X u i
  let y : Fin r→Fin b→ZMod 127 := fun u j => factor127 Y u j
  let z : Fin p→Fin t→ZMod 127 := fun u k => factor127 Z u k
  let B : Matrix (Col a b t r p) (Row a b t) (ZMod 127) :=
    fun q l => wordDigit (W.at (partialColId a b t r p q)) (rowId a b t l)
  have hmod : Function.Surjective (valueMatrix s x y z).mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨B,?_⟩
    ext ⟨i,j,k⟩ l
    change (valueMatrix s x y z).mulVec (fun q=>B q l) (i,j,k) =
      (1 : Matrix (Row a b t) (Row a b t) (ZMod 127)) (i,j,k) l
    rw [valueMatrix_action, Matrix.one_apply]
    have hc := of_decide_eq_true (hCoeff (rowId a b t (i,j,k)))
    change partCoeffSum s X Y Z ((rowId a b t).symm (rowId a b t (i,j,k))).1
      ((rowId a b t).symm (rowId a b t (i,j,k))).2.1
      ((rowId a b t).symm (rowId a b t (i,j,k))).2.2 < 8257 at hc
    simp only [Equiv.symm_apply_apply] at hc
    have hd := part_digit_mod s X Y Z W Q i j k (rowId a b t l)
      hW hQ hc (hRows (rowId a b t (i,j,k)))
    calc
      _ = (partDigit s X Y Z W i j k (rowId a b t l) : ZMod 127) := by
        simp [partDigit,partWeighted,coeffLeft,coeffMiddle,coeffRight,B,x,y,z,
          Nat.cast_add,Nat.cast_sum,Nat.cast_mul,ZMod.natCast_mod]
      _ = _ := by
        rw [← ZMod.natCast_mod _ 127,hd]
        simp only [Fin.val_inj,(rowId a b t).injective.eq_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  let xi : Fin r→Fin a→ℤ := fun u i=>factor127 X u i
  let yi : Fin r→Fin b→ℤ := fun u j=>factor127 Y u j
  let zi : Fin p→Fin t→ℤ := fun u k=>factor127 Z u k
  let A := valueMatrix s xi yi zi
  have hA : A.map (Int.castRingHom (ZMod 127))=valueMatrix s x y z := by
    ext ⟨i,j,k⟩ q
    rcases q with ⟨u,l|l⟩|⟨u,l⟩ <;>
      simp [A,valueMatrix,Matrix.map_apply,xi,yi,zi,x,y,z]
  have hc : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod A (hA ▸ hmod)
  let raw : Var a b r→ℂ := fun u=>u.2.elim (fun i : Fin a=>factor127 X u.1 i) (fun j : Fin b=>factor127 Y u.1 j)
  have hRead : (partialMatrix (t:=t) s (fun u k => (factor127 Z u k:ℂ))).map (eval raw)
    = A.map (Int.castRingHom ℂ) := by
    ext ⟨i,j,k⟩ q
    rcases q with ⟨u,l|l⟩|⟨u,l⟩ <;>
      simp [partialMatrix,Matrix.map_apply,raw,A,valueMatrix,xi,yi,zi,apply_ite] <;> split <;> simp_all
  exact ⟨raw,hRead.symm ▸ hc⟩

end
#print axioms partial_surj_of_packed127_1630
end RectangularH3.ShortPaper1630
