import GF3Wide73940Support
import GF3Wide73940LinkDonor2Geometry
import GF3WideNormalize

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

abbrev Contacts := Fin 40 → Mat 99 143
abbrev Z : Mat 90 40 := GF3Wide73940LinkDonor2.localData.Z
abbrev G : Fin 130 → Mat 143 46 := GF3Wide73940LinkDonor2.localData.G

def grouped (H : Fin 10 → Contacts) : Contacts :=
  fun k => H ⟨k.val/4, by omega⟩ k

def rk (g : Fin 10) (i : Fin 396) : Fin 40 :=
  ⟨4*g.val+i.val/99, by omega⟩
def ct (g : Fin 10) (j : Fin 396) : Fin 90 :=
  ⟨9*g.val+j.val/44, by omega⟩
def ri (g : Fin 10) (i : Fin 396) : Fin (40*99) :=
  finProdFinEquiv (rk g i, GF3Wide73940LinkDonor2.contactRow i)
def ci (g : Fin 10) (j : Fin 396) : Fin (90*46) :=
  finProdFinEquiv (ct g j, GF3Wide73940LinkDonor2.armCol j)

def N (H : Contacts) : Mat (40*99) (90*46) :=
  donor (a:=7) (b:=39) Z H G finSumFinEquiv

def Checked (g : Fin 10) (H : Contacts) : Prop :=
  ∃ B : Mat 396 396, (N H).submatrix (ri g) (ci g) * B = 1

theorem diag_aux (z : Mat 90 40) (A : Fin 130 → Mat 143 46) (H : Fin 10 → Contacts) (g : Fin 10) :
    (donor (a:=7) (b:=39) z (grouped H) A finSumFinEquiv).submatrix (ri g) (ci g) =
      (donor (a:=7) (b:=39) z (H g) A finSumFinEquiv).submatrix (ri g) (ci g) := by
  ext i j
  have h : grouped H (rk g i) = H g (rk g i) := by
    unfold grouped
    have h0 : (⟨(rk g i).val/4,by omega⟩ : Fin 10) = g := by
      apply Fin.ext
      simp only [rk]
      omega
    rw [h0]
  simp only [Matrix.submatrix_apply,donor,ri,ci,Matrix.of_apply,Equiv.symm_apply_apply,h]

theorem diag_eq (H : Fin 10 → Contacts) (g : Fin 10) :
    (N (grouped H)).submatrix (ri g) (ci g) = (N (H g)).submatrix (ri g) (ci g) :=
  diag_aux Z G H g

theorem off_aux (z : Mat 90 40) (A : Fin 130 → Mat 143 46)
    (hs : ∀ (t : Fin 90) (k : Fin 40), t.val/9 ≠ k.val/4 → z t k = 0)
    (H : Contacts) (g f : Fin 10) (h : g ≠ f) (i j : Fin 396) :
    donor (a:=7) (b:=39) z H A finSumFinEquiv (ri g i) (ci f j) = 0 := by
  have hz : z (ct f j) (rk g i) = 0 := by
    apply hs
    simp only [ct,rk]
    omega
  simp only [donor,ri,ci,Matrix.of_apply,Equiv.symm_apply_apply,hz,zero_mul]

def rows {p : ℕ} (hp : p ≤ 10) (z : Fin (p*396)) : Fin (40*99) :=
  let gi : Fin p × Fin 396 := finProdFinEquiv.symm z
  ri (Fin.castLE hp gi.1) gi.2

def cols {p : ℕ} (hp : p ≤ 10) (z : Fin (p*396)) : Fin (90*46) :=
  let gi : Fin p × Fin 396 := finProdFinEquiv.symm z
  ci (Fin.castLE hp gi.1) gi.2

theorem prefix_aux (z : Mat 90 40) (A : Fin 130 → Mat 143 46)
    (hs : ∀ (t : Fin 90) (k : Fin 40), t.val/9 ≠ k.val/4 → z t k = 0)
    {p : ℕ} (hp : p ≤ 10) (H : Fin 10 → Contacts)
    (hw : ∀ g : Fin p, ∃ B : Mat 396 396,
      (donor (a:=7) (b:=39) z (H (Fin.castLE hp g)) A finSumFinEquiv).submatrix
        (ri (Fin.castLE hp g)) (ci (Fin.castLE hp g)) * B = 1) :
    Function.Surjective ((donor (a:=7) (b:=39) z (grouped H) A finSumFinEquiv).submatrix (rows hp) id).mulVec := by
  choose B hB using hw
  apply selectedColumns_surj _ (cols hp)
  apply grouped_surjective (er := finProdFinEquiv) (ec := finProdFinEquiv) (B := B)
  · intro g f hgf i j
    simp only [Matrix.submatrix_apply,rows,cols,id_eq,Equiv.symm_apply_apply]
    apply off_aux z A hs
    exact fun h => hgf (Fin.ext (congrArg (fun k : Fin 10 => k.val) h))
  · intro g
    have he : (Matrix.of fun (i j : Fin 396) =>
        (((donor (a:=7) (b:=39) z (grouped H) A finSumFinEquiv).submatrix (rows hp) id).submatrix id (cols hp))
          (finProdFinEquiv (g,i)) (finProdFinEquiv (g,j))) =
        (donor (a:=7) (b:=39) z (grouped H) A finSumFinEquiv).submatrix (ri (Fin.castLE hp g)) (ci (Fin.castLE hp g)) := by
      ext i j
      simp only [Matrix.of_apply,Matrix.submatrix_apply,rows,cols,id_eq,Equiv.symm_apply_apply]
    rw [he,diag_aux]
    exact hB g

theorem prefix_fill {p : ℕ} (hp : p ≤ 10) (H : Fin 10 → Contacts)
    (hw : ∀ g : Fin p, Checked (Fin.castLE hp g) (H (Fin.castLE hp g))) :
    Function.Surjective ((N (grouped H)).submatrix (rows hp) id).mulVec :=
  prefix_aux Z G GF3Wide73940LinkDonor2.donor_support hp H hw

#print axioms prefix_fill
end RectangularH3.Packed3Fast.Seven39
