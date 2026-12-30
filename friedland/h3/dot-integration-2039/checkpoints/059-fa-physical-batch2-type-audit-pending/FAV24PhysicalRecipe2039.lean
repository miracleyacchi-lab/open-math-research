import FAV24ActualLeadBoxes2039
import FAV24LocalCofactor2039

open RectangularH3 Matrix
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r n k d : ℕ} {Q P : Type*} [Fintype Q] [Fintype P] [DecidableEq Q]

def transferRecipe2039 (e : Fin k⊕Fin d≃Fin n) (j : Fin d)
    (kind : Bool) (mask : Fin n→Bool) : SlotRecipe2039 n k d :=
  if kind then .kernel e j mask else .single (e (.inr j))

def physicalLeadSelect2039 (localQ : Fin n↪Q) (e : Fin k⊕Fin d≃Fin n)
    (j : Fin d) (kind : Bool) (mask : Fin n→Bool) (sign : ℂ) : Q→ℂ :=
  Function.extend localQ
    (fun t=>if (if kind then mask t else decide (t=e (.inr j))) then sign else 0)
    (fun _=>0)

/-- The actual arbitrary-length V24 transfer row: one same physical W,
one actual eval, the real source owner coordinate enumeration, and one
nonzero cofactor scalar. The supplied scalar-isolation condition is the
explicit monomial formula, not a geometric rank or column supply. -/
theorem physical_transfer_recipe2039
    (owner : Fin r→Fin a) (next : Fin a→Fin a) (l u : Q→Fin r)
    (Y : Fin r→Fin b→ℂ) (Z : Fin r→Fin c→ℂ) (L : Fin a→Q→P→ℂ)
    (s : P→Fin r) (m : P→Fin b→Fin r) (src : P→Fin b→Bool)
    (q0 : P→Q) (qs : P→Fin b→Q)
    (hl0 : ∀p,l (q0 p)=s p)
    (hls : ∀p i,src p i=true→l (qs p i)=m p i)
    (p : P) (g : Fin a) (eval : Fin r)
    (localQ : Fin n↪Q) (mark : Fin n→Fin r)
    (physical : ∀i,l (localQ i)=mark i)
    (F : Matrix (Fin b) (Fin k) ℂ)
    (killNext : ∀i,src p i=false→Matrix.vecMul (Y (m p i)) F=0)
    (spark : Packet.Spark ((Matrix.of (fun i j=>Y (mark i) j))*F))
    (e : Fin k⊕Fin d≃Fin n) (sel : Fin d)
    (selEq : localQ (e (.inr sel))=q0 p)
    (support : ∀q,cofactorIndexSupport2039 src q0 qs q p→q∈Set.range localQ)
    (disj : ∀i,src p i=true→∀j,localQ (e (.inr j))≠qs p i)
    (unit : IsUnit (packetBasis2039 Y (m p)))
    (kind : Bool) (mask : Fin n→Bool) (sign : ℂ) (nz : sign≠0)
    (heval : ∀q,cofactorIndexSupport2039 src q0 qs q p→u q=eval)
    (hL : ∀i q,cofactorIndexSupport2039 src q0 qs q p→
      L i q p=if i=g then physicalLeadSelect2039 localQ e sel kind mask sign q else 0) :
    Packet.box (Packet.axis g)
      (Matrix.vecMul ((transferRecipe2039 e sel kind mask).row
        ((Matrix.of (fun i j=>Y (mark i) j))*F))
        (fun i=>Y (mark i))) (Z eval)∈
      (physicalMatrix2039 owner next l u Y Z L s m src q0 qs).mulVecLin.range := by
  classical
  let W := cofactorW2039 Y s m src q0 qs
  let scalar := sign*(packetBasis2039 Y (m p)).det
  have nzdet : (packetBasis2039 Y (m p)).det≠0 :=
    (((Matrix.isUnit_iff_isUnit_det _)).mp unit).ne_zero
  have hscalar : scalar≠0 := mul_ne_zero nz nzdet
  let κ := physicalLeadSelect2039 localQ e sel kind mask sign
  let coeff := (transferRecipe2039 e sel kind mask).row
    ((Matrix.of (fun i j=>Y (mark i) j))*F)
  have eq := local_cofactor_normalized2039 Y s m src q0 qs l hl0 hls p localQ mark physical
    F killNext spark e sel selEq support disj
  apply physicalRecipeBox2039 owner next l u Y Z L s m src q0 qs p g eval κ localQ mark physical
    coeff scalar hscalar
  · intro q h
    exact heval q (cofactor_actual_support2039 Y s m src q0 qs q p h)
  · intro i q h
    exact hL i q (cofactor_actual_support2039 Y s m src q0 qs q p h)
  · intro q hn
    by_contra h
    exact hn (support q (cofactor_actual_support2039 Y s m src q0 qs q p h))
  · intro j
    change κ (localQ j)*W (localQ j) p=scalar*coeff j
    have hκ := localQ.injective.extend_apply
      (fun t=>if (if kind then mask t else decide (t=e (.inr sel))) then sign else 0)
      (fun _=>0) j
    unfold κ physicalLeadSelect2039
    rw [hκ]
    have hW := congrFun eq j
    change W (localQ j) p=_ at hW
    cases kind with
    | false =>
      by_cases h : j=e (.inr sel)
      · subst j
        have hw := (normalizedKernel2039_valid _ spark e sel).2 sel
        rw [hW,hw]
        simp [coeff,transferRecipe2039,SlotRecipe2039.row,scalar]
      · simp [h,coeff,transferRecipe2039,SlotRecipe2039.row]
    | true =>
      rw [hW]
      cases hm : mask j <;> simp [hm,coeff,transferRecipe2039,SlotRecipe2039.row,scalar,mul_assoc]

#print axioms physical_transfer_recipe2039
end
end RectangularH3.FA2039S
