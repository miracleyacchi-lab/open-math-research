import FAV24BaselineBoxes2039
import FAV24CommonGrid2039
import FAV24SlotRecipes2039

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q P : Type*} [Fintype Q] [Fintype P] [DecidableEq Q]

/-- The literal physical leading column gives one actual box at its
evaluation mark once coefficient-wise scalar limit isolation is known. -/
theorem physicalLeadBox2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) (p : P) (g : Fin a) (eval : Fin r)
    (κ : Q→ℂ)
    (heval : ∀q,cofactorW2039 Y s m src q0 qs q p≠0→u q=eval)
    (hL : ∀i q,cofactorW2039 Y s m src q0 qs q p≠0→
        L i q p=(if i=g then κ q else 0)) :
    Packet.box (Packet.axis g)
      (fun j=>∑q,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j) (Z eval)∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have eq : Packet.box (Packet.axis g)
      (fun j=>∑q,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j) (Z eval) =
      fun i=>T i (.inr p) := by
    ext i
    rcases i with ⟨i,j,k⟩
    change (if g=i then 1 else 0) *
      ((∑q,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j)*Z eval k) =
      ∑q,L i q p*Y (l q) j*Z (u q) k*cofactorW2039 Y s m src q0 qs q p
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hw : cofactorW2039 Y s m src q0 qs q p=0
    · simp [hw]
    · rw [hL i q hw,heval q hw]
      by_cases hi : i=g
      · simp [hi]
        ring
      · have hn : g≠i := Ne.symm hi
        simp [hi,hn]
  rw [eq]
  exact physical_col_mem2039 T _

/-- Cofactor scaling is removed on the ENTIRE physical leading box, not on
its receiver fragments. The local owner pair enumeration is the actual same
mark list; no unrelated coefficient basis is substituted. -/
theorem physicalRecipeBox2039 {n : ℕ}
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q) (p : P) (g : Fin a) (eval : Fin r)
    (κ : Q→ℂ) (localQ : Fin n↪Q) (mark : Fin n→Fin r)
    (physical : ∀i,l (localQ i)=mark i)
    (coeff : Fin n→ℂ) (scalar : ℂ) (nonzero : scalar≠0)
    (heval : ∀q,cofactorW2039 Y s m src q0 qs q p≠0→u q=eval)
    (hL : ∀i q,cofactorW2039 Y s m src q0 qs q p≠0→
        L i q p=(if i=g then κ q else 0))
    (outside : ∀q,q∉Set.range localQ→cofactorW2039 Y s m src q0 qs q p=0)
    (coord : ∀j,κ (localQ j)*cofactorW2039 Y s m src q0 qs (localQ j) p=scalar*coeff j) :
    Packet.box (Packet.axis g) (Matrix.vecMul coeff (fun i=>Y (mark i))) (Z eval)∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let T := physicalMatrix2039 owner next l u Y Z L s m src q0 qs
  have h := physicalLeadBox2039 owner next l u Y Z L s m src q0 qs p g eval κ heval hL
  have eq (j : Fin b) :
      (∑q,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j)=
        scalar*Matrix.vecMul coeff (fun i=>Y (mark i)) j := by
    calc
      _ = ∑q∈Finset.univ.map localQ,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hi
        have h' : q∉Set.range localQ := by
          intro h
          obtain ⟨i,rfl⟩:=h
          exact hi (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        simp [outside q h']
      _ = _ := by
        rw [Finset.sum_map]
        change ∑i,κ (localQ i)*cofactorW2039 Y s m src q0 qs (localQ i) p*Y (l (localQ i)) j=_
        unfold Matrix.vecMul dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [coord i,physical i]
        ring
  have eqBox : Packet.box (Packet.axis g)
      (fun j=>∑q,κ q*cofactorW2039 Y s m src q0 qs q p*Y (l q) j) (Z eval) =
      scalar • Packet.box (Packet.axis g) (Matrix.vecMul coeff (fun i=>Y (mark i))) (Z eval) := by
    ext i
    simp only [Packet.box,Pi.smul_apply,smul_eq_mul]
    rw [eq]
    ring
  rw [eqBox] at h
  have h' := Submodule.smul_mem T.mulVecLin.range scalar⁻¹ h
  simpa [smul_smul,nonzero] using h'

#print axioms physicalLeadBox2039
#print axioms physicalRecipeBox2039
end
end RectangularH3.FA2039S
